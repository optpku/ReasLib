/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedRestart
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedOutput

/-!
# Output selection for a stopped restart attempt

The output index selects a primal point and a multiplier from a finite
stopped attempt. The paired index and attempt record has the reference output
law. Evaluating the record gives the selected point and multiplier almost
surely, and recovers the success indicator and the squared KKT residual
restricted to success. The selected point and multiplier are almost everywhere
measurable.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace LALM.Correction

universe u v

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : Parameters h x₀ multiplier₀}
variable {confidence : ℝ} {K : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
variable {hK : 2 ≤ K}
variable {Q B b : ℕ+}

open StoppedAttemptAnalysis
open StoppedSafeguardedRestart

/-- The squared residual selected from one stopped restart
attempt. -/
@[expose] noncomputable def selectedStoppedResidual
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal
    (KKT.residual f c
      (StoppedAttempt.point (restart.attempt i)
        (restart.outputIndex i ω + 1) ω)
      (StoppedAttempt.multiplier (restart.attempt i)
        (restart.outputIndex i ω + 1) ω) ^ 2)

/-- The success/residual observable of one stopped attempt. -/
@[expose] noncomputable def stoppedSuccessResidualObservable
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) (ω : Ω) : ℝ≥0∞ × ℝ≥0∞ :=
  ((successEvent restart i).indicator (fun _ ↦ 1) ω,
    (successEvent restart i).indicator (selectedStoppedResidual restart i) ω)

/-- The actual selector paired with its finite stopped
attempt observable. -/
@[expose] noncomputable def stoppedOutputJoint
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) (ω : Ω) : stoppedAttemptOutputRecordType Ξ n m K :=
  (restart.outputIndex i ω,
    stoppedAttemptFiniteObservable (restart.attempt i) ω)

/-- Finite-record success is exactly stopped-attempt
success on an actual attempt observable. -/
theorem finiteObservable_mem_successRecord_iff
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) (ω : Ω) :
    stoppedAttemptFiniteObservable (restart.attempt i) ω ∈
        successRecord (Ξ := Ξ) (n := n) (m := m) K X ↔
      ω ∈ successEvent restart i := by
  change ω ∈ (fun ω ↦ stoppedAttemptFiniteObservable (restart.attempt i) ω) ⁻¹'
      successRecord (Ξ := Ξ) (n := n) (m := m) K X ↔
    ω ∈ successEvent restart i
  rw [successRecord_preimage restart i]

/-- The actual selector/record pair has the reference
product law used by the finite attempt certificate. -/
theorem hasLaw_stoppedOutputJoint
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) : ProbabilityTheory.HasLaw (stoppedOutputJoint restart i)
      (stoppedAttemptOutputMeasure (restart.attempt i) hK) ℙ := by
  let observable := fun ω ↦
    stoppedAttemptFiniteObservable (restart.attempt i) ω
  have hobservable : Measurable observable :=
    measurable_stoppedAttemptFiniteObservable (restart.attempt i)
  have hobservableLaw : ProbabilityTheory.HasLaw observable
      (ℙ.map observable) ℙ :=
    ⟨hobservable.aemeasurable, rfl⟩
  have hjointLaw := (restart.outputIndex_indep_attempt i).hasLaw_prod
    (restart.outputIndex_hasLaw i) hobservableLaw
  rw [StoppedAttemptAnalysis.stoppedAttemptOutputMeasure_def]
  change ProbabilityTheory.HasLaw
    (fun ω ↦ (restart.outputIndex i ω, observable ω)) _ ℙ
  exact hjointLaw

/-- Evaluating the record residual on an actual
selector/attempt pair gives the success-restricted raw residual almost surely. -/
theorem outputResidualIntegrand_actual
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) :
    (fun ω ↦ outputResidualIntegrand (h := h) K X
        (stoppedOutputJoint restart i ω)) =ᵐ[ℙ]
      fun ω ↦ (successEvent restart i).indicator
        (selectedStoppedResidual restart i) ω := by
  filter_upwards [ae_outputIndex_mem_uniformRange restart i] with ω hindex
  have hindexLt : restart.outputIndex i ω + 1 < K + 1 := by
    have hbounds := Finset.mem_Icc.mp hindex
    omega
  by_cases hsuccess : ω ∈ successEvent restart i
  · have hrecord : stoppedOutputJoint restart i ω ∈
        successfulOutputRecord (Ξ := Ξ) (n := n) (m := m) K X := by
      apply (StoppedAttemptAnalysis.mem_successfulOutputRecord_iff K X _).mpr
      exact ⟨hindex,
        (finiteObservable_mem_successRecord_iff restart i ω).mpr hsuccess⟩
    have hattemptSuccess :
        ω ∈ StoppedAttempt.successEvent (restart.attempt i) := by
      rw [← successEvent_eq_attempt_success restart i]
      exact hsuccess
    have hselectedOne : 1 ≤ restart.outputIndex i ω + 1 := by omega
    have hselectedK : restart.outputIndex i ω + 1 ≤ K := by
      have hbounds := Finset.mem_Icc.mp hindex
      omega
    have hselectedX : StoppedAttempt.point (restart.attempt i)
        (restart.outputIndex i ω + 1) ω ∈ X :=
      (StoppedAttempt.mem_successEvent_iff_points_mem
        (restart.attempt i) ω).mp hattemptSuccess _ hselectedOne hselectedK
    have hXregion : X ⊆ h.region := fun x hx ↦
      (restart.attempt i).region_condition.thickening_subset
        (Metric.self_subset_cthickening X hx)
    have hselectedRegion :
        StoppedAttempt.point (restart.attempt i)
            (restart.outputIndex i ω + 1) ω ∈ h.region := by
      apply hXregion
      exact hselectedX
    have hextension := KKT.residualExtension_eq h
      (z := (StoppedAttempt.point (restart.attempt i)
          (restart.outputIndex i ω + 1) ω,
        StoppedAttempt.multiplier (restart.attempt i)
          (restart.outputIndex i ω + 1) ω)) hselectedRegion
    rw [StoppedAttemptAnalysis.outputResidualIntegrand_def,
      Set.indicator_of_mem hrecord, Set.indicator_of_mem hsuccess]
    simp only [stoppedOutputJoint]
    rw [stoppedAttemptFiniteObservable_point (restart.attempt i)
        (restart.outputIndex i ω + 1) hindexLt ω,
      stoppedAttemptFiniteObservable_multiplier (restart.attempt i)
        (restart.outputIndex i ω + 1) hindexLt ω,
      hextension]
    rfl
  · have hrecord : stoppedOutputJoint restart i ω ∉
        successfulOutputRecord (Ξ := Ξ) (n := n) (m := m) K X := by
      intro hrecord
      have hrecordSuccess :=
        (StoppedAttemptAnalysis.mem_successfulOutputRecord_iff K X _).mp hrecord
      exact hsuccess
        ((finiteObservable_mem_successRecord_iff restart i ω).mp hrecordSuccess.2)
    rw [StoppedAttemptAnalysis.outputResidualIntegrand_def,
      Set.indicator_of_notMem hrecord, Set.indicator_of_notMem hsuccess]

/-- The record success weight agrees almost surely
with the actual stopped success indicator. -/
private theorem stoppedOutputRecordSuccessWeight_actual
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) :
    (fun ω ↦
      (successfulOutputRecord (Ξ := Ξ) (n := n) (m := m) K X).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) (stoppedOutputJoint restart i ω)) =ᵐ[ℙ]
      fun ω ↦ (successEvent restart i).indicator (fun _ ↦ 1) ω := by
  filter_upwards [ae_outputIndex_mem_uniformRange restart i] with ω hindex
  by_cases hsuccess : ω ∈ successEvent restart i
  · have hrecord : stoppedOutputJoint restart i ω ∈
        successfulOutputRecord (Ξ := Ξ) (n := n) (m := m) K X := by
      apply (StoppedAttemptAnalysis.mem_successfulOutputRecord_iff K X _).mpr
      exact ⟨hindex,
        (finiteObservable_mem_successRecord_iff restart i ω).mpr hsuccess⟩
    rw [Set.indicator_of_mem hrecord, Set.indicator_of_mem hsuccess]
  · have hrecord : stoppedOutputJoint restart i ω ∉
        successfulOutputRecord (Ξ := Ξ) (n := n) (m := m) K X := by
      intro hrecord
      have hrecordSuccess :=
        (StoppedAttemptAnalysis.mem_successfulOutputRecord_iff K X _).mp hrecord
      exact hsuccess
        ((finiteObservable_mem_successRecord_iff restart i ω).mp hrecordSuccess.2)
    rw [Set.indicator_of_notMem hrecord, Set.indicator_of_notMem hsuccess]

/-- The record summary agrees almost surely with the
actual stopped success/residual observable. -/
theorem stoppedOutputRecordSummary_actual
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) :
    (fun ω ↦ stoppedOutputRecordSummary (h := h) K X
      (stoppedOutputJoint restart i ω)) =ᵐ[ℙ]
        stoppedSuccessResidualObservable restart i := by
  filter_upwards [stoppedOutputRecordSuccessWeight_actual restart i,
    outputResidualIntegrand_actual restart i] with ω hsuccess hresidual
  exact Prod.ext hsuccess hresidual

/-- The selected primal point from one stopped
attempt. -/
@[expose] noncomputable def selectedStoppedPoint
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  StoppedAttempt.point (restart.attempt i)
    (restart.outputIndex i ω + 1) ω

/-- The selected multiplier from one stopped attempt. -/
@[expose] noncomputable def selectedStoppedMultiplier
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  StoppedAttempt.multiplier (restart.attempt i)
    (restart.outputIndex i ω + 1) ω

/-- The finite record primal evaluator agrees almost
everywhere with the actual selected stopped path. -/
theorem stoppedOutputRecordPoint_actual
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) :
    (fun ω ↦ stoppedOutputRecordPoint (stoppedOutputJoint restart i ω)) =ᵐ[ℙ]
      selectedStoppedPoint restart i := by
  filter_upwards [ae_outputIndex_mem_uniformRange restart i] with ω hindex
  have hbounds := Finset.mem_Icc.mp hindex
  have hk : restart.outputIndex i ω + 1 < K + 1 := by omega
  simpa only [stoppedOutputRecordPoint, stoppedOutputJoint,
    selectedStoppedPoint] using
    stoppedAttemptFiniteObservable_point (restart.attempt i)
      (restart.outputIndex i ω + 1) hk ω

/-- The finite record multiplier evaluator agrees
almost everywhere with the actual selected stopped path. -/
theorem stoppedOutputRecordMultiplier_actual
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) :
    (fun ω ↦ stoppedOutputRecordMultiplier (stoppedOutputJoint restart i ω)) =ᵐ[ℙ]
      selectedStoppedMultiplier restart i := by
  filter_upwards [ae_outputIndex_mem_uniformRange restart i] with ω hindex
  have hbounds := Finset.mem_Icc.mp hindex
  have hk : restart.outputIndex i ω + 1 < K + 1 := by omega
  simpa only [stoppedOutputRecordMultiplier, stoppedOutputJoint,
    selectedStoppedMultiplier] using
    stoppedAttemptFiniteObservable_multiplier (restart.attempt i)
      (restart.outputIndex i ω + 1) hk ω

/-- The selected primal point of a fixed stopped attempt is
almost everywhere measurable. -/
theorem selectedStoppedPoint_aemeasurable
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) : AEMeasurable (selectedStoppedPoint restart i) ℙ := by
  have hjoint : AEMeasurable (stoppedOutputJoint restart i) ℙ :=
    (hasLaw_stoppedOutputJoint restart i).aemeasurable
  have hcomp : AEMeasurable
      (fun ω ↦ stoppedOutputRecordPoint (stoppedOutputJoint restart i ω)) ℙ :=
    measurable_stoppedOutputRecordPoint.comp_aemeasurable hjoint
  exact hcomp.congr (stoppedOutputRecordPoint_actual restart i)

/-- The selected multiplier of a fixed stopped attempt is
almost everywhere measurable. -/
theorem selectedStoppedMultiplier_aemeasurable
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) : AEMeasurable (selectedStoppedMultiplier restart i) ℙ := by
  have hjoint : AEMeasurable (stoppedOutputJoint restart i) ℙ :=
    (hasLaw_stoppedOutputJoint restart i).aemeasurable
  have hcomp : AEMeasurable
      (fun ω ↦ stoppedOutputRecordMultiplier (stoppedOutputJoint restart i ω)) ℙ :=
    measurable_stoppedOutputRecordMultiplier.comp_aemeasurable hjoint
  exact hcomp.congr (stoppedOutputRecordMultiplier_actual restart i)

end LALM.Correction

end

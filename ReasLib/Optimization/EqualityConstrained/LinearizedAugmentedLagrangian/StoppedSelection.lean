/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedOutput
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedRestart

/-!
# Output selection from finite stopped restart records

Independence of the selector and the attempt gives their joint record the
product law. Evaluating that record agrees almost surely with selecting
the primal point and multiplier at the successor of the output index.
The selected squared KKT residual integrated over success agrees with
the canonical uniform-output integral.

The summary of one attempt consists of its success indicator and the
selected residual restricted to success. These summaries are almost
everywhere measurable and inherit independence across attempts.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace LALM.FiniteStopped

universe u v

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : LALM.Parameters h x₀ multiplier₀}
variable {confidence : ℝ} {K : ℕ}
variable {X : Set (EuclideanSpace ℝ (Fin n))} {hK : 2 ≤ K}

open StoppedAttemptAnalysis
open StoppedSafeguardedRestart
open LALM.Correction.StoppedAttemptAnalysis
  (stoppedAttemptOutputRecordType successfulOutputRecord
   stoppedOutputRecordPoint
   stoppedOutputRecordMultiplier outputResidualIntegrand
   measurable_stoppedOutputRecordPoint measurable_stoppedOutputRecordMultiplier
   measurable_outputResidualIntegrand stoppedOutputRecordSummary
   measurable_stoppedOutputRecordSummary)

/-- The actual selector paired with its finite stopped-attempt
observable. -/
@[expose] noncomputable def stoppedOutputJoint
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (P := P)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) (omega : Ω) : stoppedAttemptOutputRecordType Ξ n m K :=
  (restart.outputIndex i omega,
    stoppedAttemptFiniteObservable (restart.attempt i) omega)

/-- The actual selector-record pair has the finite
reference product law. -/
theorem hasLaw_stoppedOutputJoint
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (P := P)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) : ProbabilityTheory.HasLaw (stoppedOutputJoint restart i)
      (stoppedAttemptOutputMeasure (restart.attempt i) hK) P := by
  let observable := fun omega ↦
    stoppedAttemptFiniteObservable (restart.attempt i) omega
  have hobservable : Measurable observable :=
    measurable_stoppedAttemptFiniteObservable (restart.attempt i)
  have hobservableLaw : ProbabilityTheory.HasLaw observable
      (P.map observable) P :=
    ⟨hobservable.aemeasurable, rfl⟩
  have hjointLaw := (restart.outputIndex_indep_attempt i).hasLaw_prod
    (restart.outputIndex_hasLaw i) hobservableLaw
  change ProbabilityTheory.HasLaw
    (fun omega ↦ (restart.outputIndex i omega, observable omega)) _ P
  exact hjointLaw

/-- The primal point selected from one finite stopped attempt. -/
@[expose] noncomputable def selectedStoppedPoint
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (P := P)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) (omega : Ω) : EuclideanSpace ℝ (Fin n) :=
  canonicalPointNat (restart.attempt i)
    (restart.outputIndex i omega + 1) omega

/-- The multiplier selected from one finite stopped attempt. -/
@[expose] noncomputable def selectedStoppedMultiplier
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (P := P)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) (omega : Ω) : EuclideanSpace ℝ (Fin m) :=
  canonicalMultiplierNat (restart.attempt i)
    (restart.outputIndex i omega + 1) omega

/-- The record primal evaluator agrees almost surely
with the selected finite stopped primal point. -/
theorem stoppedOutputRecordPoint_actual
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (P := P)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) :
    (fun omega ↦ stoppedOutputRecordPoint
      (stoppedOutputJoint restart i omega)) =ᵐ[P]
      selectedStoppedPoint restart i := by
  filter_upwards [ae_outputIndex_mem_uniformRange restart i] with omega hindex
  have hbounds := Finset.mem_Icc.mp hindex
  have hselectedLe : restart.outputIndex i omega + 1 ≤ K := by omega
  change (stoppedAttemptFiniteObservable (restart.attempt i) omega).2.1
      (Fin.ofNat (K + 1) (restart.outputIndex i omega + 1)) =
    canonicalPointNat (restart.attempt i)
      (restart.outputIndex i omega + 1) omega
  exact finiteObservable_point_eq_canonicalPointNat (restart.attempt i)
    (restart.outputIndex i omega + 1) hselectedLe omega

/-- The record multiplier evaluator agrees almost
surely with the selected finite stopped multiplier. -/
theorem stoppedOutputRecordMultiplier_actual
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (P := P)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) :
    (fun omega ↦ stoppedOutputRecordMultiplier
      (stoppedOutputJoint restart i omega)) =ᵐ[P]
      selectedStoppedMultiplier restart i := by
  filter_upwards [ae_outputIndex_mem_uniformRange restart i] with omega hindex
  have hbounds := Finset.mem_Icc.mp hindex
  have hselectedLe : restart.outputIndex i omega + 1 ≤ K := by omega
  change (stoppedAttemptFiniteObservable (restart.attempt i) omega).2.2.1
      (Fin.ofNat (K + 1) (restart.outputIndex i omega + 1)) =
    canonicalMultiplierNat (restart.attempt i)
      (restart.outputIndex i omega + 1) omega
  exact finiteObservable_multiplier_eq_canonicalMultiplierNat (restart.attempt i)
    (restart.outputIndex i omega + 1) hselectedLe omega

/-- The selected finite stopped primal point is almost
everywhere measurable. -/
theorem selectedStoppedPoint_aemeasurable
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (P := P)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) : AEMeasurable (selectedStoppedPoint restart i) P := by
  have hjoint := hasLaw_stoppedOutputJoint restart i
  have hcomp : AEMeasurable
      (fun omega ↦ stoppedOutputRecordPoint
        (stoppedOutputJoint restart i omega)) P :=
    measurable_stoppedOutputRecordPoint.comp_aemeasurable
      hjoint.aemeasurable
  exact hcomp.congr (stoppedOutputRecordPoint_actual restart i)

/-- The selected finite stopped multiplier is almost
everywhere measurable. -/
theorem selectedStoppedMultiplier_aemeasurable
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (P := P)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) : AEMeasurable (selectedStoppedMultiplier restart i) P := by
  have hjoint := hasLaw_stoppedOutputJoint restart i
  have hcomp : AEMeasurable
      (fun omega ↦ stoppedOutputRecordMultiplier
        (stoppedOutputJoint restart i omega)) P :=
    measurable_stoppedOutputRecordMultiplier.comp_aemeasurable
      hjoint.aemeasurable
  exact hcomp.congr (stoppedOutputRecordMultiplier_actual restart i)

/-- The squared residual selected from one finite stopped
restart attempt. -/
@[expose] noncomputable def selectedStoppedResidual
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (P := P)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) (omega : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal
    (KKT.residual f c
      (selectedStoppedPoint restart i omega)
      (selectedStoppedMultiplier restart i omega) ^ 2)

/-- Evaluating the finite record integrand on an
actual selector-attempt pair gives the success-restricted selected residual
almost surely. -/
theorem outputResidualIntegrand_actual
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (P := P)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) :
    (fun omega ↦ outputResidualIntegrand (h := h) K X
        (stoppedOutputJoint restart i omega)) =ᵐ[P]
      fun omega ↦ (successEvent restart i).indicator
        (selectedStoppedResidual restart i) omega := by
  filter_upwards [ae_outputIndex_mem_uniformRange restart i] with omega hindex
  have hbounds := Finset.mem_Icc.mp hindex
  have hselectedLe : restart.outputIndex i omega + 1 ≤ K := by omega
  have hrecordSuccess : stoppedOutputJoint restart i omega ∈
        successfulOutputRecord
          (Ξ := Ξ) (n := n) (m := m) K X ↔
      omega ∈ successEvent restart i := by
    change (restart.outputIndex i omega ∈ Finset.Icc 1 (K - 1) ∧
      stoppedAttemptFiniteObservable (restart.attempt i) omega ∈
        LALM.Correction.successRecord (Ξ := Ξ) (n := n) (m := m) K X) ↔ _
    rw [stoppedAttemptFiniteObservable_mem_successRecord_iff]
    exact and_iff_right hindex
  by_cases hsuccess : omega ∈ successEvent restart i
  · have hrecord := hrecordSuccess.mpr hsuccess
    have hpointX : canonicalPointNat (restart.attempt i)
        (restart.outputIndex i omega + 1) omega ∈ X := by
      rw [canonicalPointNat_eq_point (restart.attempt i)
        (restart.outputIndex i omega + 1) hselectedLe omega]
      let k : Fin K := ⟨restart.outputIndex i omega, by omega⟩
      have hmem := ((restart.attempt i).mem_successEvent_iff_points_mem omega).mp
        hsuccess k
      have hendpoint :
          (⟨restart.outputIndex i omega + 1,
            Nat.lt_succ_iff.mpr hselectedLe⟩ : Fin (K + 1)) = k.succ := by
        apply Fin.ext
        rfl
      rwa [hendpoint]
    have hpointRegion : canonicalPointNat (restart.attempt i)
        (restart.outputIndex i omega + 1) omega ∈ h.region :=
      (restart.attempt i).region_condition.thickening_subset
        (Metric.self_subset_cthickening X hpointX)
    have hextension := KKT.residualExtension_eq h
      (z := (canonicalPointNat (restart.attempt i)
          (restart.outputIndex i omega + 1) omega,
        canonicalMultiplierNat (restart.attempt i)
          (restart.outputIndex i omega + 1) omega)) hpointRegion
    unfold outputResidualIntegrand
    rw [Set.indicator_of_mem hrecord, Set.indicator_of_mem hsuccess]
    change ENNReal.ofReal
        (KKT.residualExtension h
          ((stoppedAttemptFiniteObservable (restart.attempt i) omega).2.1
              (Fin.ofNat (K + 1) (restart.outputIndex i omega + 1)),
            (stoppedAttemptFiniteObservable (restart.attempt i) omega).2.2.1
              (Fin.ofNat (K + 1) (restart.outputIndex i omega + 1))) ^ 2) = _
    rw [finiteObservable_point_eq_canonicalPointNat (restart.attempt i)
        (restart.outputIndex i omega + 1) hselectedLe omega,
      finiteObservable_multiplier_eq_canonicalMultiplierNat (restart.attempt i)
        (restart.outputIndex i omega + 1) hselectedLe omega,
      hextension]
    rfl
  · have hrecord : stoppedOutputJoint restart i omega ∉
        successfulOutputRecord
          (Ξ := Ξ) (n := n) (m := m) K X :=
      fun hrecord ↦ hsuccess (hrecordSuccess.mp hrecord)
    unfold outputResidualIntegrand
    rw [Set.indicator_of_notMem hrecord, Set.indicator_of_notMem hsuccess]

/-- The actual success-restricted selected residual integral is
exactly the canonical product-law numerator. -/
theorem successRestrictedSelectedResidual_eq_canonicalNumerator
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (P := P)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) :
    (∫⁻ omega in successEvent restart i,
      selectedStoppedResidual restart i omega ∂P) =
      canonicalUniformSuccessResidualNumerator (restart.attempt i) hK := by
  have hsuccess : MeasurableSet (successEvent restart i) :=
    measurableSet_successEvent restart i
  have hjoint := hasLaw_stoppedOutputJoint restart i
  have hintegrand := measurable_outputResidualIntegrand
    (Ξ := Ξ) (m := m) (h := h) K X
    (restart.attempt i).measurableSet_localization
  calc
    (∫⁻ omega in successEvent restart i,
        selectedStoppedResidual restart i omega ∂P) =
        ∫⁻ omega, (successEvent restart i).indicator
          (selectedStoppedResidual restart i) omega ∂P :=
      (lintegral_indicator₀ hsuccess.nullMeasurableSet _).symm
    _ = ∫⁻ omega, outputResidualIntegrand (h := h) K X
        (stoppedOutputJoint restart i omega) ∂P := by
      exact lintegral_congr_ae
        (outputResidualIntegrand_actual restart i).symm
    _ = ∫⁻ record, outputResidualIntegrand (h := h) K X record
        ∂stoppedAttemptOutputMeasure (restart.attempt i) hK :=
      hjoint.lintegral_comp hintegrand.aemeasurable
    _ = canonicalUniformSuccessResidualNumerator (restart.attempt i) hK :=
      stoppedOutputRecordIntegral_eq_canonicalNumerator
        (restart.attempt i) hK

/-- The success weight and restricted selected residual of one
finite stopped restart attempt. -/
@[expose] noncomputable def stoppedSuccessResidualObservable
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (P := P)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) (omega : Ω) : ℝ≥0∞ × ℝ≥0∞ :=
  ((successEvent restart i).indicator (fun _ ↦ 1) omega,
    (successEvent restart i).indicator
      (selectedStoppedResidual restart i) omega)

/-- The record summary agrees almost surely with the
actual success/residual observable. -/
theorem stoppedOutputRecordSummary_actual
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (P := P)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) :
    (fun omega ↦ stoppedOutputRecordSummary (h := h) K X
      (stoppedOutputJoint restart i omega)) =ᵐ[P]
        stoppedSuccessResidualObservable restart i := by
  filter_upwards [ae_outputIndex_mem_uniformRange restart i,
    outputResidualIntegrand_actual restart i] with
      omega hindex hresidual
  have hrecordSuccess : stoppedOutputJoint restart i omega ∈
        successfulOutputRecord
          (Ξ := Ξ) (n := n) (m := m) K X ↔
      omega ∈ successEvent restart i := by
    change (restart.outputIndex i omega ∈ Finset.Icc 1 (K - 1) ∧
      stoppedAttemptFiniteObservable (restart.attempt i) omega ∈
        LALM.Correction.successRecord (Ξ := Ξ) (n := n) (m := m) K X) ↔ _
    rw [stoppedAttemptFiniteObservable_mem_successRecord_iff]
    exact and_iff_right hindex
  unfold stoppedOutputRecordSummary stoppedSuccessResidualObservable
  apply Prod.ext
  · by_cases hsuccess : omega ∈ successEvent restart i
    · rw [Set.indicator_of_mem (hrecordSuccess.mpr hsuccess),
        Set.indicator_of_mem hsuccess]
    · rw [Set.indicator_of_notMem
          (fun hrecord ↦ hsuccess (hrecordSuccess.mp hrecord)),
        Set.indicator_of_notMem hsuccess]
  · exact hresidual

/-- Each actual finite stopped success/residual observable is
almost everywhere measurable. -/
theorem stoppedSuccessResidualObservable_aemeasurable
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (P := P)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) :
    AEMeasurable (stoppedSuccessResidualObservable restart i) P := by
  have hjoint := hasLaw_stoppedOutputJoint restart i
  have hsummary := measurable_stoppedOutputRecordSummary
    (Ξ := Ξ) (m := m) (h := h) K X
    (restart.attempt i).measurableSet_localization
  have hcomp : AEMeasurable
      (fun omega ↦ stoppedOutputRecordSummary (h := h) K X
        (stoppedOutputJoint restart i omega)) P :=
    hsummary.comp_aemeasurable hjoint.aemeasurable
  exact hcomp.congr (stoppedOutputRecordSummary_actual restart i)

/-- Mutually independent finite attempt records induce
mutually independent success/residual observables. -/
theorem stoppedSuccessResidualObservable_iIndep
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (P := P)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X)) :
    ProbabilityTheory.iIndepFun
      (fun i ↦ stoppedSuccessResidualObservable restart i) P := by
  let joint : ℕ → Ω → stoppedAttemptOutputRecordType Ξ n m K :=
    fun i ↦ stoppedOutputJoint restart i
  let summary : ℕ → stoppedAttemptOutputRecordType Ξ n m K →
      ℝ≥0∞ × ℝ≥0∞ :=
    fun _i ↦ stoppedOutputRecordSummary (h := h) K X
  have hjoint : ∀ i, AEMeasurable (joint i) P := by
    intro i
    exact (hasLaw_stoppedOutputJoint restart i).aemeasurable
  have hsummary : ∀ i, AEMeasurable (summary i) (P.map (joint i)) := by
    intro i
    exact (measurable_stoppedOutputRecordSummary
      (Ξ := Ξ) (m := m) (h := h) K X
      (restart.attempt i).measurableSet_localization).aemeasurable
  have hrecord := restart.independent_attempt.comp₀ summary hjoint hsummary
  have hactual : ∀ i, (summary i ∘ joint i) =ᵐ[P]
      stoppedSuccessResidualObservable restart i := by
    intro i
    exact stoppedOutputRecordSummary_actual restart i
  exact hrecord.congr hactual

end LALM.FiniteStopped

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Independence.Integration
public import ReasLib.MeasureTheory.MeasurableSpace.CountableCover
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedSelection
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.CertifiedStoppedRestart

/-!
# Residual of the first successful stopped correction attempt

Each fixed attempt contributes a success-restricted integral of its selected squared KKT
residual. The event that this attempt is the first success intersects its success event
with all earlier failures. Independence factors out the earlier failures, so a uniform
success-restricted bound controls the residual mean square of the returned pair.

The returned primal point and multiplier are almost everywhere measurable under
almost-sure termination. The certified restart's residual rate gives a sufficient
iteration bound for a stochastic ε-KKT pair.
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

/-- The fixed-attempt selected residual integral is exactly the
certificate's reference product-law numerator. -/
theorem successRestrictedSelectedResidual_eq_certificateNumerator
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := ℙ) (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) :
    (∫⁻ ω in successEvent certified.restart i,
      selectedStoppedResidual certified.restart i ω ∂ℙ) =
      successRestrictedResidualNumerator (certified.restart.attempt i) hK := by
  have hsuccess : MeasurableSet (successEvent certified.restart i) :=
    StoppedSafeguardedRestart.measurableSet_successEvent certified.restart i
  have hjoint := hasLaw_stoppedOutputJoint certified.restart i
  calc
    (∫⁻ ω in successEvent certified.restart i,
        selectedStoppedResidual certified.restart i ω ∂ℙ) =
        ∫⁻ ω, (successEvent certified.restart i).indicator
          (selectedStoppedResidual certified.restart i) ω ∂ℙ :=
      (lintegral_indicator₀ hsuccess.nullMeasurableSet _).symm
    _ = ∫⁻ ω, outputResidualIntegrand (h := h) K X
        (stoppedOutputJoint certified.restart i ω) ∂ℙ := by
      exact lintegral_congr_ae
        (outputResidualIntegrand_actual certified.restart i).symm
    _ = ∫⁻ output, outputResidualIntegrand (h := h) K X output
        ∂stoppedAttemptOutputMeasure (certified.restart.attempt i) hK :=
      hjoint.lintegral_comp
        (measurable_outputResidualIntegrand K X
          (certified.restart.attempt_localization_measurableSet i)).aemeasurable
    _ = successRestrictedResidualNumerator (certified.restart.attempt i) hK := by
      rw [successRestrictedResidualNumerator_def]

/-- The record success/residual summary is
almost-everywhere measurable under the certificate's reference law. -/
theorem stoppedOutputRecordSummary_aemeasurable
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := ℙ) (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) :
    AEMeasurable (stoppedOutputRecordSummary (h := h) K X)
      (stoppedAttemptOutputMeasure (certified.restart.attempt i) hK) := by
  exact (measurable_const.indicator
      (StoppedAttemptAnalysis.measurableSet_successfulOutputRecord K X
        (certified.restart.attempt_localization_measurableSet i))).aemeasurable.prodMk
    (measurable_outputResidualIntegrand K X
      (certified.restart.attempt_localization_measurableSet i)).aemeasurable

/-- The actual success/residual observables of a
certified stopped restart are almost-everywhere measurable. -/
theorem certified_stoppedSuccessResidual_aemeasurable
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := ℙ) (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) :
    AEMeasurable (stoppedSuccessResidualObservable certified.restart i) ℙ := by
  have hjoint := hasLaw_stoppedOutputJoint certified.restart i
  have hrecord : AEMeasurable
      (stoppedOutputRecordSummary (h := h) K X)
      (ℙ.map (stoppedOutputJoint certified.restart i)) := by
    rw [hjoint.map_eq]
    exact stoppedOutputRecordSummary_aemeasurable certified i
  have hcomp : AEMeasurable
      (fun ω ↦ stoppedOutputRecordSummary (h := h) K X
        (stoppedOutputJoint certified.restart i ω)) ℙ :=
    hrecord.comp_aemeasurable hjoint.aemeasurable
  exact hcomp.congr (stoppedOutputRecordSummary_actual certified.restart i)

/-- Complete stopped attempts induce mutually independent
success/residual observables. -/
theorem certified_stoppedSuccessResidual_iIndep
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := ℙ) (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X)) :
    ProbabilityTheory.iIndepFun
      (fun i ↦ stoppedSuccessResidualObservable certified.restart i) ℙ := by
  let f : ℕ → Ω → stoppedAttemptOutputRecordType Ξ n m K :=
    fun i ↦ stoppedOutputJoint certified.restart i
  let g : ℕ → stoppedAttemptOutputRecordType Ξ n m K →
      ℝ≥0∞ × ℝ≥0∞ :=
    fun _i ↦ stoppedOutputRecordSummary (h := h) K X
  have hf : ∀ i, AEMeasurable (f i) ℙ := by
    intro i
    exact (hasLaw_stoppedOutputJoint certified.restart i).aemeasurable
  have hg : ∀ i, AEMeasurable (g i) (ℙ.map (f i)) := by
    intro i
    change AEMeasurable
      (stoppedOutputRecordSummary (h := h) K X)
      (ℙ.map (stoppedOutputJoint certified.restart i))
    rw [(hasLaw_stoppedOutputJoint certified.restart i).map_eq]
    exact stoppedOutputRecordSummary_aemeasurable certified i
  have hrecord := certified.restart.independent_attempt.comp₀ g hf hg
  have hactual : ∀ i, (g i ∘ f i) =ᵐ[ℙ]
      stoppedSuccessResidualObservable certified.restart i := by
    intro i
    exact stoppedOutputRecordSummary_actual certified.restart i
  have hrecord' := hrecord.congr hactual
  simpa only [Function.comp_apply, f, g] using hrecord'

/-- The event that every stopped attempt before `i` fails. -/
@[expose] def priorStoppedFailureEvent
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) : Set Ω :=
  ⋂ j ∈ Finset.range i, (successEvent restart j)ᶜ

/-- The indicator of prior stopped-attempt failure. -/
@[expose] noncomputable def priorStoppedFailureWeight
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) (ω : Ω) : ℝ≥0∞ :=
  (priorStoppedFailureEvent restart i).indicator (fun _ ↦ 1) ω

/-- The expected squared residual of the returned stopped pair. -/
@[expose] noncomputable def stoppedResidualMeanSquare
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X)) : ℝ≥0∞ :=
  KKT.Stochastic.residualMeanSquare ℙ f c
    (StoppedSafeguardedRestart.returnedPoint restart)
    (StoppedSafeguardedRestart.returnedMultiplier restart)

/-- The returned residual is the selected residual at the
defaulted first-accepted attempt. -/
theorem stoppedReturnedResidual_eq_selected
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (ω : Ω) :
    ENNReal.ofReal
        (KKT.residual f c (StoppedSafeguardedRestart.returnedPoint restart ω)
          (StoppedSafeguardedRestart.returnedMultiplier restart ω) ^ 2) =
      selectedStoppedResidual restart
        ((StoppedSafeguardedRestart.firstAccepted restart ω).untopD 0) ω := by
  rw [StoppedSafeguardedRestart.returnedPoint_apply,
    StoppedSafeguardedRestart.returnedMultiplier_apply]
  rfl

/-- For a finite extended natural number, extraction with a default agrees with
extraction using the proof of finiteness. -/
private lemma stoppedUntopD_eq_untop (a : ℕ∞) (d : ℕ) (ha : a ≠ ⊤) :
    a.untopD d = a.untop ha := by
  cases a using ENat.recTopCoe with
  | top => exact False.elim (ha rfl)
  | coe k => rfl

/-- A finite first-accepted index lies in its success event. -/
theorem stoppedSelected_mem_success
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (ω : Ω) (htermination : firstAccepted restart ω ≠ ⊤) :
    ω ∈ successEvent restart ((firstAccepted restart ω).untopD 0) := by
  have hindex : (firstAccepted restart ω).untopD 0 =
      (firstAccepted restart ω).untop htermination := by
    exact stoppedUntopD_eq_untop _ 0 htermination
  rw [hindex]
  have hcompletion := firstAccepted_completion restart ω htermination
  rw [completionIndicator_eq_true] at hcompletion
  exact hcompletion

/-- The first-accepted fiber is prior failure intersected with
the current stopped success event. -/
theorem stoppedFirstAcceptedFiber_eq
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) :
    {ω | firstAccepted restart ω = (i : ℕ∞)} =
      priorStoppedFailureEvent restart i ∩ successEvent restart i := by
  ext ω
  rw [Set.mem_ofPred_eq, firstAccepted_eq_coe_iff]
  simp only [priorStoppedFailureEvent, Set.mem_inter_iff, Set.mem_iInter,
    Set.mem_compl_iff, Finset.mem_range]
  constructor
  · rintro ⟨hsuccess, hprior⟩
    constructor
    · intro j hj hmem
      apply hprior j hj
      exact (completionIndicator_eq_true restart j ω).mpr hmem
    · exact (completionIndicator_eq_true restart i ω).mp hsuccess
  · rintro ⟨hprior, hsuccess⟩
    constructor
    · exact (completionIndicator_eq_true restart i ω).mpr hsuccess
    · intro j hj hcompletion
      exact hprior j hj ((completionIndicator_eq_true restart j ω).mp hcompletion)

/-- Prior stopped failures are measurable. -/
theorem measurableSet_priorStoppedFailureEvent
    (_hX : MeasurableSet X)
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) : MeasurableSet (priorStoppedFailureEvent restart i) := by
  unfold priorStoppedFailureEvent
  apply (Finset.range i).measurableSet_biInter
  intro j hj
  exact (StoppedSafeguardedRestart.measurableSet_successEvent restart j).compl

/-- Every finite first-accepted fiber is measurable. -/
theorem measurableSet_stoppedFirstAcceptedFiber
    (hX : MeasurableSet X)
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) : MeasurableSet {ω | firstAccepted restart ω = (i : ℕ∞)} := by
  rw [stoppedFirstAcceptedFiber_eq restart i]
  exact (measurableSet_priorStoppedFailureEvent hX restart i).inter
    (StoppedSafeguardedRestart.measurableSet_successEvent restart i)

/-- Almost-sure termination makes the union of all
finite first-accepted fibers conull. -/
theorem stoppedFirstAcceptedFiberUnion_ae
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (htermination : ∀ᵐ omega ∂ℙ, firstAccepted restart omega ≠ ⊤) :
    ∀ᵐ omega ∂ℙ,
      omega ∈ ⋃ i : ℕ, {omega | firstAccepted restart omega = (i : ℕ∞)} := by
  filter_upwards [htermination] with omega hfinite
  cases hvalue : firstAccepted restart omega using ENat.recTopCoe with
  | top => exact False.elim (hfinite hvalue)
  | coe i => exact Set.mem_iUnion.mpr ⟨i, hvalue⟩

/-- Under almost-sure termination, the returned primal point is
almost everywhere measurable. -/
theorem returnedPoint_aemeasurable
    (hX : MeasurableSet X)
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (htermination : ∀ᵐ omega ∂ℙ, firstAccepted restart omega ≠ ⊤) :
    AEMeasurable (StoppedSafeguardedRestart.returnedPoint restart) ℙ := by
  let sets : ℕ → Set Ω := fun i ↦
    {omega | firstAccepted restart omega = (i : ℕ∞)}
  have hsets (i : ℕ) : NullMeasurableSet (sets i) ℙ :=
    (measurableSet_stoppedFirstAcceptedFiber hX restart i).nullMeasurableSet
  have hcover : ∀ᵐ omega ∂ℙ, omega ∈ ⋃ i, sets i := by
    simpa only [sets] using stoppedFirstAcceptedFiberUnion_ae restart htermination
  have heq (i : ℕ) (omega : Ω) (homega : omega ∈ sets i) :
      StoppedSafeguardedRestart.returnedPoint restart omega =
        selectedStoppedPoint restart i omega := by
    have hindex : (firstAccepted restart omega).untopD 0 = i := by
      rw [homega]
      rfl
    rw [StoppedSafeguardedRestart.returnedPoint_apply]
    unfold selectedStoppedPoint
    rw [hindex]
  exact aemeasurable_of_eq_on_countable_cover sets hsets hcover
    (selectedStoppedPoint restart) (StoppedSafeguardedRestart.returnedPoint restart)
    (fun i ↦ selectedStoppedPoint_aemeasurable restart i) heq

/-- Under almost-sure termination, the returned multiplier is
almost everywhere measurable. -/
theorem returnedMultiplier_aemeasurable
    (hX : MeasurableSet X)
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (htermination : ∀ᵐ omega ∂ℙ, firstAccepted restart omega ≠ ⊤) :
    AEMeasurable (StoppedSafeguardedRestart.returnedMultiplier restart) ℙ := by
  let sets : ℕ → Set Ω := fun i ↦
    {omega | firstAccepted restart omega = (i : ℕ∞)}
  have hsets (i : ℕ) : NullMeasurableSet (sets i) ℙ :=
    (measurableSet_stoppedFirstAcceptedFiber hX restart i).nullMeasurableSet
  have hcover : ∀ᵐ omega ∂ℙ, omega ∈ ⋃ i, sets i := by
    simpa only [sets] using stoppedFirstAcceptedFiberUnion_ae restart htermination
  have heq (i : ℕ) (omega : Ω) (homega : omega ∈ sets i) :
      StoppedSafeguardedRestart.returnedMultiplier restart omega =
        selectedStoppedMultiplier restart i omega := by
    have hindex : (firstAccepted restart omega).untopD 0 = i := by
      rw [homega]
      rfl
    rw [StoppedSafeguardedRestart.returnedMultiplier_apply]
    unfold selectedStoppedMultiplier
    rw [hindex]
  exact aemeasurable_of_eq_on_countable_cover sets hsets hcover
    (selectedStoppedMultiplier restart)
      (StoppedSafeguardedRestart.returnedMultiplier restart)
    (fun i ↦ selectedStoppedMultiplier_aemeasurable restart i) heq

/-- Multiplying prior failure by current success gives the
indicator of the corresponding first-accepted fiber. -/
private theorem priorStoppedFailureWeight_mul_success
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) (ω : Ω) :
    priorStoppedFailureWeight restart i ω *
        (stoppedSuccessResidualObservable restart i ω).1 =
      {ω | firstAccepted restart ω = (i : ℕ∞)}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) ω := by
  change priorStoppedFailureWeight restart i ω *
      (successEvent restart i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = _
  by_cases hprior : ω ∈ priorStoppedFailureEvent restart i
  · by_cases hsuccess : ω ∈ successEvent restart i
    · have hfiber : ω ∈ {ω | firstAccepted restart ω = (i : ℕ∞)} := by
        rw [stoppedFirstAcceptedFiber_eq restart i]
        exact ⟨hprior, hsuccess⟩
      unfold priorStoppedFailureWeight
      rw [Set.indicator_of_mem hprior, Set.indicator_of_mem hsuccess,
        Set.indicator_of_mem hfiber, one_mul]
    · have hnotFiber : ω ∉ {ω | firstAccepted restart ω = (i : ℕ∞)} := by
        rw [stoppedFirstAcceptedFiber_eq restart i]
        exact fun hfiber ↦ hsuccess hfiber.2
      unfold priorStoppedFailureWeight
      rw [Set.indicator_of_mem hprior, Set.indicator_of_notMem hsuccess,
        Set.indicator_of_notMem hnotFiber, mul_zero]
  · have hnotFiber : ω ∉ {ω | firstAccepted restart ω = (i : ℕ∞)} := by
      rw [stoppedFirstAcceptedFiber_eq restart i]
      exact fun hfiber ↦ hprior hfiber.1
    unfold priorStoppedFailureWeight
    rw [Set.indicator_of_notMem hprior, Set.indicator_of_notMem hnotFiber,
      zero_mul]

/-- On a first-accepted fiber, the returned residual is the
selected residual of that fixed stopped attempt. -/
theorem stoppedReturnedResidual_eq_selected_on_fiber
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) (ω : Ω)
    (hfirst : firstAccepted restart ω = (i : ℕ∞)) :
    ENNReal.ofReal
        (KKT.residual f c (returnedPoint restart ω)
          (returnedMultiplier restart ω) ^ 2) =
      selectedStoppedResidual restart i ω := by
  have hindex : (firstAccepted restart ω).untopD 0 = i := by
    rw [hfirst]
    rfl
  calc
    ENNReal.ofReal
        (KKT.residual f c (returnedPoint restart ω)
          (returnedMultiplier restart ω) ^ 2) =
        selectedStoppedResidual restart
          ((firstAccepted restart ω).untopD 0) ω :=
      stoppedReturnedResidual_eq_selected restart ω
    _ = selectedStoppedResidual restart i ω := by rw [hindex]

/-- Multiplying prior failure by the current restricted
residual gives the returned residual restricted to that fiber. -/
private theorem priorStoppedFailureWeight_mul_residual
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) (ω : Ω) :
    priorStoppedFailureWeight restart i ω *
        (stoppedSuccessResidualObservable restart i ω).2 =
      {ω | firstAccepted restart ω = (i : ℕ∞)}.indicator
        (fun ω ↦ ENNReal.ofReal
          (KKT.residual f c (returnedPoint restart ω)
            (returnedMultiplier restart ω) ^ 2)) ω := by
  change priorStoppedFailureWeight restart i ω *
      (successEvent restart i).indicator
        (selectedStoppedResidual restart i) ω = _
  by_cases hprior : ω ∈ priorStoppedFailureEvent restart i
  · by_cases hsuccess : ω ∈ successEvent restart i
    · have hfiber : ω ∈ {ω | firstAccepted restart ω = (i : ℕ∞)} := by
        rw [stoppedFirstAcceptedFiber_eq restart i]
        exact ⟨hprior, hsuccess⟩
      unfold priorStoppedFailureWeight
      rw [Set.indicator_of_mem hprior, Set.indicator_of_mem hsuccess,
        Set.indicator_of_mem hfiber, one_mul]
      exact (stoppedReturnedResidual_eq_selected_on_fiber restart i ω hfiber).symm
    · have hnotFiber : ω ∉ {ω | firstAccepted restart ω = (i : ℕ∞)} := by
        rw [stoppedFirstAcceptedFiber_eq restart i]
        exact fun hfiber ↦ hsuccess hfiber.2
      unfold priorStoppedFailureWeight
      rw [Set.indicator_of_mem hprior, Set.indicator_of_notMem hsuccess,
        Set.indicator_of_notMem hnotFiber, mul_zero]
  · have hnotFiber : ω ∉ {ω | firstAccepted restart ω = (i : ℕ∞)} := by
      rw [stoppedFirstAcceptedFiber_eq restart i]
      exact fun hfiber ↦ hprior hfiber.1
    unfold priorStoppedFailureWeight
    rw [Set.indicator_of_notMem hprior, Set.indicator_of_notMem hnotFiber,
      zero_mul]

/-- The finite tuple all-zero weight used to summarize
the strict prefix of independent success/residual observables. -/
private noncomputable def allFirstCoordinatesZeroWeight
    {ι : Type*} (z : ι → ℝ≥0∞ × ℝ≥0∞) : ℝ≥0∞ :=
  {z | ∀ j, (z j).1 = 0}.indicator (fun _ ↦ 1) z

/-- The finite all-zero summary is measurable. -/
private theorem measurable_allFirstCoordinatesZeroWeight
    {ι : Type*} [Finite ι] :
    Measurable (allFirstCoordinatesZeroWeight (ι := ι)) := by
  have hcoordinate (j : ι) : Measurable
      (fun z : ι → ℝ≥0∞ × ℝ≥0∞ ↦ (z j).1) :=
    measurable_fst.comp (measurable_pi_apply j)
  unfold allFirstCoordinatesZeroWeight
  apply measurable_const.indicator
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j ↦
    (measurableSet_singleton (0 : ℝ≥0∞)).preimage (hcoordinate j)

/-- The finite all-zero summary agrees pointwise with
the prior-failure indicator. -/
private theorem allFirstCoordinatesZeroWeight_eq_prior
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (i : ℕ) (ω : Ω) :
    allFirstCoordinatesZeroWeight
        (fun j : Finset.range i ↦ stoppedSuccessResidualObservable restart j ω) =
      priorStoppedFailureWeight restart i ω := by
  classical
  by_cases hprior : ω ∈ priorStoppedFailureEvent restart i
  · have hfail : ∀ j ∈ Finset.range i, ω ∉ successEvent restart j := by
      simpa only [priorStoppedFailureEvent, Set.mem_iInter, Set.mem_compl_iff]
        using hprior
    have hsummary :
        (fun j : Finset.range i ↦ stoppedSuccessResidualObservable restart j ω) ∈
          {z | ∀ j, (z j).1 = 0} := by
      intro j
      unfold stoppedSuccessResidualObservable
      change (successEvent restart j).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) ω = 0
      rw [Set.indicator_of_notMem (hfail j j.property)]
    unfold allFirstCoordinatesZeroWeight priorStoppedFailureWeight
    rw [Set.indicator_of_mem hsummary, Set.indicator_of_mem hprior]
  · have hsummary :
        (fun j : Finset.range i ↦ stoppedSuccessResidualObservable restart j ω) ∉
          {z | ∀ j, (z j).1 = 0} := by
      intro hall
      apply hprior
      simp only [priorStoppedFailureEvent, Set.mem_iInter, Set.mem_compl_iff]
      intro j hj hsuccess
      have hzero := hall ⟨j, hj⟩
      unfold stoppedSuccessResidualObservable at hzero
      change (successEvent restart j).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) ω = 0 at hzero
      rw [Set.indicator_of_mem hsuccess] at hzero
      exact one_ne_zero hzero
    unfold allFirstCoordinatesZeroWeight priorStoppedFailureWeight
    rw [Set.indicator_of_notMem hsummary, Set.indicator_of_notMem hprior]

/-- Prior failures are independent of the current
success/residual observable whenever the stopped attempt observables are
mutually independent. -/
theorem priorStoppedFailureWeight_indep
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (hsummaryMeas : ∀ i,
      AEMeasurable (stoppedSuccessResidualObservable restart i) ℙ)
    (hsummaryIndep : ProbabilityTheory.iIndepFun
      (fun i ↦ stoppedSuccessResidualObservable restart i) ℙ)
    (i : ℕ) : ProbabilityTheory.IndepFun
      (priorStoppedFailureWeight restart i)
      (stoppedSuccessResidualObservable restart i) ℙ := by
  classical
  have hdisjoint : Disjoint (Finset.range i) {i} := by simp
  have htuple := hsummaryIndep.indepFun_finset₀
    (Finset.range i) {i} hdisjoint hsummaryMeas
  have hprojected := htuple.comp
    measurable_allFirstCoordinatesZeroWeight
    (measurable_pi_apply ⟨i, Finset.mem_singleton_self i⟩)
  refine hprojected.congr ?_ ?_
  · exact Filter.Eventually.of_forall fun ω ↦
      allFirstCoordinatesZeroWeight_eq_prior restart i ω
  · exact Filter.Eventually.of_forall fun _ ↦ rfl

/-- A fixed stopped-attempt success-restricted integral bound
transfers to its first-accepted fiber. -/
theorem stoppedFirstAcceptedFiberResidual_le
    (hX : MeasurableSet X)
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (bound : ℝ≥0∞)
    (hsummaryMeas : ∀ i,
      AEMeasurable (stoppedSuccessResidualObservable restart i) ℙ)
    (hsummaryIndep : ProbabilityTheory.iIndepFun
      (fun i ↦ stoppedSuccessResidualObservable restart i) ℙ)
    (hfixed : ∀ i,
      (∫⁻ ω in successEvent restart i,
        selectedStoppedResidual restart i ω ∂ℙ) ≤
        ℙ (successEvent restart i) * bound)
    (i : ℕ) :
    (∫⁻ ω in {ω | firstAccepted restart ω = (i : ℕ∞)},
      ENNReal.ofReal
        (KKT.residual f c (returnedPoint restart ω)
          (returnedMultiplier restart ω) ^ 2) ∂ℙ) ≤
      ℙ {ω | firstAccepted restart ω = (i : ℕ∞)} * bound := by
  have hpriorNull : MeasurableSet (priorStoppedFailureEvent restart i) :=
    measurableSet_priorStoppedFailureEvent hX restart i
  have hfiberNull : MeasurableSet
      {ω | firstAccepted restart ω = (i : ℕ∞)} :=
    measurableSet_stoppedFirstAcceptedFiber hX restart i
  have hsuccessNull : MeasurableSet (successEvent restart i) :=
    StoppedSafeguardedRestart.measurableSet_successEvent restart i
  have hpriorMeas : AEMeasurable (priorStoppedFailureWeight restart i) ℙ := by
    unfold priorStoppedFailureWeight
    exact aemeasurable_const.indicator₀ hpriorNull.nullMeasurableSet
  have hcurrentMeas := hsummaryMeas i
  have hindependent := priorStoppedFailureWeight_indep restart hsummaryMeas
    hsummaryIndep i
  have hfactorResidual :
      (∫⁻ ω, priorStoppedFailureWeight restart i ω *
          (stoppedSuccessResidualObservable restart i ω).2 ∂ℙ) =
        (∫⁻ ω, priorStoppedFailureWeight restart i ω ∂ℙ) *
          ∫⁻ ω, (stoppedSuccessResidualObservable restart i ω).2 ∂ℙ :=
    ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
      hpriorMeas hcurrentMeas.snd
        (hindependent.comp measurable_id measurable_snd)
  have hfactorSuccess :
      (∫⁻ ω, priorStoppedFailureWeight restart i ω *
          (stoppedSuccessResidualObservable restart i ω).1 ∂ℙ) =
        (∫⁻ ω, priorStoppedFailureWeight restart i ω ∂ℙ) *
          ∫⁻ ω, (stoppedSuccessResidualObservable restart i ω).1 ∂ℙ :=
    ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
      hpriorMeas hcurrentMeas.fst
        (hindependent.comp measurable_id measurable_fst)
  have hcurrentResidualIntegral :
      (∫⁻ ω, (stoppedSuccessResidualObservable restart i ω).2 ∂ℙ) =
        ∫⁻ ω in successEvent restart i,
          selectedStoppedResidual restart i ω ∂ℙ := by
    unfold stoppedSuccessResidualObservable
    exact lintegral_indicator₀ hsuccessNull.nullMeasurableSet _
  have hcurrentSuccessIntegral :
      (∫⁻ ω, (stoppedSuccessResidualObservable restart i ω).1 ∂ℙ) =
        ℙ (successEvent restart i) := by
    unfold stoppedSuccessResidualObservable
    exact lintegral_indicator_one₀ hsuccessNull.nullMeasurableSet
  have hmeasureFiber :
      ℙ {ω | firstAccepted restart ω = (i : ℕ∞)} =
        (∫⁻ ω, priorStoppedFailureWeight restart i ω ∂ℙ) *
          ℙ (successEvent restart i) := by
    calc
      ℙ {ω | firstAccepted restart ω = (i : ℕ∞)} =
          ∫⁻ ω, {ω | firstAccepted restart ω = (i : ℕ∞)}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) ω ∂ℙ :=
        (lintegral_indicator_one₀ hfiberNull.nullMeasurableSet).symm
      _ = ∫⁻ ω, priorStoppedFailureWeight restart i ω *
          (stoppedSuccessResidualObservable restart i ω).1 ∂ℙ := by
        apply lintegral_congr
        intro ω
        exact (priorStoppedFailureWeight_mul_success restart i ω).symm
      _ = (∫⁻ ω, priorStoppedFailureWeight restart i ω ∂ℙ) *
          ∫⁻ ω, (stoppedSuccessResidualObservable restart i ω).1 ∂ℙ :=
        hfactorSuccess
      _ = (∫⁻ ω, priorStoppedFailureWeight restart i ω ∂ℙ) *
          ℙ (successEvent restart i) := by
        rw [hcurrentSuccessIntegral]
  calc
    (∫⁻ ω in {ω | firstAccepted restart ω = (i : ℕ∞)},
      ENNReal.ofReal
        (KKT.residual f c (returnedPoint restart ω)
          (returnedMultiplier restart ω) ^ 2) ∂ℙ) =
        ∫⁻ ω, {ω | firstAccepted restart ω = (i : ℕ∞)}.indicator
          (fun ω ↦ ENNReal.ofReal
            (KKT.residual f c (returnedPoint restart ω)
              (returnedMultiplier restart ω) ^ 2)) ω ∂ℙ :=
      (lintegral_indicator₀ hfiberNull.nullMeasurableSet _).symm
    _ = ∫⁻ ω, priorStoppedFailureWeight restart i ω *
        (stoppedSuccessResidualObservable restart i ω).2 ∂ℙ := by
      apply lintegral_congr
      intro ω
      exact (priorStoppedFailureWeight_mul_residual restart i ω).symm
    _ = (∫⁻ ω, priorStoppedFailureWeight restart i ω ∂ℙ) *
        ∫⁻ ω, (stoppedSuccessResidualObservable restart i ω).2 ∂ℙ :=
      hfactorResidual
    _ = (∫⁻ ω, priorStoppedFailureWeight restart i ω ∂ℙ) *
        (∫⁻ ω in successEvent restart i,
          selectedStoppedResidual restart i ω ∂ℙ) := by
      rw [hcurrentResidualIntegral]
    _ ≤ (∫⁻ ω, priorStoppedFailureWeight restart i ω ∂ℙ) *
        (ℙ (successEvent restart i) * bound) :=
      mul_le_mul_right (hfixed i) _
    _ = ((∫⁻ ω, priorStoppedFailureWeight restart i ω ∂ℙ) *
        ℙ (successEvent restart i)) * bound :=
      (mul_assoc _ _ _).symm
    _ = ℙ {ω | firstAccepted restart ω = (i : ℕ∞)} * bound := by
      rw [← hmeasureFiber]

/-- A uniform success-restricted integral bound passes through
the almost-surely terminating first-success mixture. -/
theorem stoppedResidualMeanSquare_le_of_successRestricted
    (hX : MeasurableSet X)
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (bound : ℝ≥0∞)
    (htermination : ∀ᵐ ω ∂ℙ, firstAccepted restart ω ≠ ⊤)
    (hsummaryMeas : ∀ i,
      AEMeasurable (stoppedSuccessResidualObservable restart i) ℙ)
    (hsummaryIndep : ProbabilityTheory.iIndepFun
      (fun i ↦ stoppedSuccessResidualObservable restart i) ℙ)
    (hfixed : ∀ i,
      (∫⁻ ω in successEvent restart i,
        selectedStoppedResidual restart i ω ∂ℙ) ≤
        ℙ (successEvent restart i) * bound) :
    stoppedResidualMeanSquare restart ≤ bound := by
  have hdisjoint : Pairwise fun i j : ℕ ↦
      Disjoint {ω | firstAccepted restart ω = (i : ℕ∞)}
        {ω | firstAccepted restart ω = (j : ℕ∞)} := by
    intro i j hij
    rw [Set.disjoint_left]
    intro ω hi hj
    apply hij
    apply ENat.natCast_inj.mp
    exact hi.symm.trans hj
  have haedisjoint : Pairwise fun i j : ℕ ↦
      AEDisjoint ℙ {ω | firstAccepted restart ω = (i : ℕ∞)}
        {ω | firstAccepted restart ω = (j : ℕ∞)} :=
    hdisjoint.aedisjoint
  have hfiberMeas (i : ℕ) : MeasurableSet
      {ω | firstAccepted restart ω = (i : ℕ∞)} :=
    measurableSet_stoppedFirstAcceptedFiber hX restart i
  have hunionAE : ∀ᵐ ω ∂ℙ,
      ω ∈ ⋃ i : ℕ, {ω | firstAccepted restart ω = (i : ℕ∞)} :=
    stoppedFirstAcceptedFiberUnion_ae restart htermination
  have hunionMeasure :
      ℙ (⋃ i : ℕ, {ω | firstAccepted restart ω = (i : ℕ∞)}) = 1 := by
    calc
      ℙ (⋃ i : ℕ, {ω | firstAccepted restart ω = (i : ℕ∞)}) =
          ℙ Set.univ := measure_congr (Filter.eventuallyEqSet_univ.mpr hunionAE)
      _ = 1 := measure_univ
  calc
    stoppedResidualMeanSquare restart =
        ∫⁻ ω, ENNReal.ofReal
          (KKT.residual f c (returnedPoint restart ω)
            (returnedMultiplier restart ω) ^ 2) ∂ℙ := by
      rw [stoppedResidualMeanSquare, KKT.Stochastic.residualMeanSquare_def]
    _ = ∫⁻ ω in ⋃ i : ℕ, {ω | firstAccepted restart ω = (i : ℕ∞)},
        ENNReal.ofReal
          (KKT.residual f c (returnedPoint restart ω)
            (returnedMultiplier restart ω) ^ 2) ∂ℙ := by
      rw [Measure.restrict_eq_self_of_ae_mem hunionAE]
    _ = ∑' i : ℕ,
        ∫⁻ ω in {ω | firstAccepted restart ω = (i : ℕ∞)},
          ENNReal.ofReal
            (KKT.residual f c (returnedPoint restart ω)
              (returnedMultiplier restart ω) ^ 2) ∂ℙ :=
      lintegral_iUnion₀ (fun i ↦ (hfiberMeas i).nullMeasurableSet)
        haedisjoint _
    _ ≤ ∑' i : ℕ,
        ℙ {ω | firstAccepted restart ω = (i : ℕ∞)} * bound :=
      ENNReal.tsum_le_tsum fun i ↦
        stoppedFirstAcceptedFiberResidual_le hX restart bound hsummaryMeas
          hsummaryIndep hfixed i
    _ = (∑' i : ℕ,
        ℙ {ω | firstAccepted restart ω = (i : ℕ∞)}) * bound :=
      ENNReal.tsum_mul_right
    _ = ℙ (⋃ i : ℕ,
        {ω | firstAccepted restart ω = (i : ℕ∞)}) * bound := by
      rw [measure_iUnion₀ haedisjoint
        (fun i ↦ (hfiberMeas i).nullMeasurableSet)]
    _ = 1 * bound := by rw [hunionMeasure]
    _ = bound := one_mul bound

namespace CertifiedStoppedSafeguardedRestart

/-- Almost-sure termination makes both components of the
returned stopped pair almost everywhere measurable. -/
theorem returnedPair_aemeasurable
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := ℙ) (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (hX : MeasurableSet X) :
    AEMeasurable (StoppedSafeguardedRestart.returnedPoint certified.restart) ℙ ∧
      AEMeasurable
        (StoppedSafeguardedRestart.returnedMultiplier certified.restart) ℙ := by
  have htermination := certified.terminatesAE confidence_pos confidence_lt_one hX
  exact ⟨returnedPoint_aemeasurable hX certified.restart htermination,
    returnedMultiplier_aemeasurable hX certified.restart htermination⟩

/-- A certified stopped restart transfers a uniform finite
success-restricted integral bound to the residual of its first accepted pair. -/
theorem returnedResidualMeanSquare_le
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := ℙ) (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (bound : ℝ≥0∞)
    (hbound : ∀ i, (certified.certificate i).residualPerSuccessBound ≤ bound)
    (hX : MeasurableSet X) :
    KKT.Stochastic.residualMeanSquare ℙ f c
      (StoppedSafeguardedRestart.returnedPoint certified.restart)
      (StoppedSafeguardedRestart.returnedMultiplier certified.restart) ≤ bound := by
  have htermination := certified.terminatesAE confidence_pos confidence_lt_one hX
  have hsummaryMeas : ∀ i,
      AEMeasurable (stoppedSuccessResidualObservable certified.restart i) ℙ :=
    fun i ↦ certified_stoppedSuccessResidual_aemeasurable certified i
  have hsummaryIndep := certified_stoppedSuccessResidual_iIndep certified
  have hfixed : ∀ i,
      (∫⁻ ω in successEvent certified.restart i,
        selectedStoppedResidual certified.restart i ω ∂ℙ) ≤
      ℙ (successEvent certified.restart i) * bound := by
    intro i
    calc
      (∫⁻ ω in successEvent certified.restart i,
          selectedStoppedResidual certified.restart i ω ∂ℙ) =
          successRestrictedResidualNumerator
            (certified.restart.attempt i) hK :=
        successRestrictedSelectedResidual_eq_certificateNumerator certified i
      _ ≤ ℙ (StoppedAttemptAnalysis.successEvent
          (certified.restart.attempt i)) *
          (certified.certificate i).residualPerSuccessBound :=
        certified.attempt_restrictedResidual_le i
      _ = ℙ (successEvent certified.restart i) *
          (certified.certificate i).residualPerSuccessBound := by
        rw [successEvent_eq_attempt_success certified.restart i,
          ← StoppedAttemptAnalysis.successEvent_eq_stoppedAttempt]
      _ ≤ ℙ (successEvent certified.restart i) * bound :=
        mul_le_mul_right (hbound i) _
  simpa only [stoppedResidualMeanSquare] using
    stoppedResidualMeanSquare_le_of_successRestricted hX certified.restart bound
      htermination hsummaryMeas hsummaryIndep hfixed

/-- The returned pair has residual mean square at most
`C_st / ((1 - confidence) * (K - 1))` when every attempt certificate bounds
its residual per success by this rate. -/
theorem returnedResidualMeanSquare_le_rate
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := ℙ) (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (hX : MeasurableSet X)
    (hbound : ∀ i,
      (certified.certificate i).residualPerSuccessBound ≤
        ENNReal.ofReal
          (stochasticComplexityConstant h oracle params /
            ((1 - confidence) * ((K : ℝ) - 1)))) :
    KKT.Stochastic.residualMeanSquare ℙ f c
      (StoppedSafeguardedRestart.returnedPoint certified.restart)
      (StoppedSafeguardedRestart.returnedMultiplier certified.restart) ≤
        ENNReal.ofReal
          (stochasticComplexityConstant h oracle params /
            ((1 - confidence) * ((K : ℝ) - 1))) := by
  exact returnedResidualMeanSquare_le certified confidence_pos confidence_lt_one
    _ hbound hX

/-- A certified stopped restart returns a stochastic `ε`-KKT pair when the
per-success certificate bounds satisfy the residual rate and the horizon
satisfies the iteration bound for `ε`. -/
theorem isApproximatePair_of_iterationBound
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := ℙ) (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (hX : MeasurableSet X)
    (ε : ℝ≥0) (ε_pos : 0 < ε)
    (hbound : ∀ i,
      (certified.certificate i).residualPerSuccessBound ≤
        ENNReal.ofReal
          (stochasticComplexityConstant h oracle params /
            ((1 - confidence) * ((K : ℝ) - 1))))
    (h_iterations : stochasticComplexityConstant h oracle params *
        (ε : ℝ)⁻¹ ^ 2 ≤
      (1 - confidence) * ((K : ℝ) - 1)) :
    KKT.Stochastic.IsApproximatePair ℙ f c ε
      (StoppedSafeguardedRestart.returnedPoint certified.restart)
      (StoppedSafeguardedRestart.returnedMultiplier certified.restart) := by
  have hmeas := returnedPair_aemeasurable certified confidence_pos
    confidence_lt_one hX
  have hepsilon : 0 < (ε : ℝ) := by
    exact_mod_cast ε_pos
  have hepsilonNe : (ε : ℝ) ≠ 0 := hepsilon.ne'
  have hKnat : 1 < K := by omega
  have hKreal : (1 : ℝ) < (K : ℝ) := by
    exact_mod_cast hKnat
  have hdenominator :
      0 < (1 - confidence) * ((K : ℝ) - 1) :=
    mul_pos (sub_pos.mpr confidence_lt_one) (sub_pos.mpr hKreal)
  have hrealRate :
      stochasticComplexityConstant h oracle params /
          ((1 - confidence) * ((K : ℝ) - 1)) ≤
        (ε : ℝ) ^ 2 := by
    apply (div_le_iff₀ hdenominator).2
    calc
      stochasticComplexityConstant h oracle params =
          (stochasticComplexityConstant h oracle params *
            (ε : ℝ)⁻¹ ^ 2) * (ε : ℝ) ^ 2 := by
        field_simp [hepsilonNe]
      _ ≤ ((1 - confidence) * ((K : ℝ) - 1)) * (ε : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right h_iterations (sq_nonneg (ε : ℝ))
      _ = (ε : ℝ) ^ 2 *
          ((1 - confidence) * ((K : ℝ) - 1)) := by ring
  have hresidual :
      KKT.Stochastic.residualMeanSquare ℙ f c
          (StoppedSafeguardedRestart.returnedPoint certified.restart)
          (StoppedSafeguardedRestart.returnedMultiplier certified.restart) ≤
        (ε : ℝ≥0∞) ^ 2 := by
    calc
      KKT.Stochastic.residualMeanSquare ℙ f c
          (StoppedSafeguardedRestart.returnedPoint certified.restart)
          (StoppedSafeguardedRestart.returnedMultiplier certified.restart) ≤
          ENNReal.ofReal
            (stochasticComplexityConstant h oracle params /
              ((1 - confidence) * ((K : ℝ) - 1))) :=
        returnedResidualMeanSquare_le_rate certified confidence_pos
          confidence_lt_one hX hbound
      _ ≤ ENNReal.ofReal ((ε : ℝ) ^ 2) :=
        ENNReal.ofReal_le_ofReal hrealRate
      _ = (ε : ℝ≥0∞) ^ 2 := by
        rw [ENNReal.ofReal_pow (NNReal.coe_nonneg ε),
          ENNReal.ofReal_coe_nnreal]
  exact KKT.Stochastic.IsApproximatePair.of_residualMeanSquare_le
    hmeas.1 hmeas.2 hresidual

end CertifiedStoppedSafeguardedRestart

end LALM.Correction

end

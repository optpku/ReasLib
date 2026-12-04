module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedEnergy
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.PrefixLyapunov
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Linarith

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace LALM.Correction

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
variable {params : Parameters h x₀ multiplier₀}

namespace StoppedAttemptAnalysis

variable {Q B b : ℕ+} {confidence : ℝ} {K : ℕ}
variable {X : Set (EuclideanSpace ℝ (Fin n))}
variable {attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X}

/-! A finite path packages the pathwise telescope separately from the
    probabilistic error recursion. The telescope bounds active base-step
    energy by a deterministic allowance plus scaled estimator error. -/

/-- A finite stopped path with a pathwise Lyapunov telescope. -/
structure FiniteStoppedPath
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) where
  /-- The deterministic allowance for the active base-step energy. -/
  baseStepBudget : ℝ
  /-- The coefficient multiplying pathwise estimator error in the telescope. -/
  errorStepCoefficient : ℝ
  /-- The allowance is nonnegative. -/
  baseStepBudget_nonneg : 0 ≤ baseStepBudget
  /-- The telescope coefficient is nonnegative. -/
  errorStepCoefficient_nonneg : 0 ≤ errorStepCoefficient
  /-- Every finite sample path satisfies the active-prefix base-step telescope. -/
  pathwise_baseStepEnergy_le :
    ∀ ω, pathwiseBaseStepEnergy attempt ω ≤
      baseStepBudget + errorStepCoefficient * pathwiseGradientErrorEnergy attempt ω

/-- Increasing the deterministic base-step budget preserves the pathwise telescope
with the same estimator-error coefficient. -/
def FiniteStoppedPath.withLargerBudget (path : FiniteStoppedPath attempt)
    (budget : ℝ) (hle : path.baseStepBudget ≤ budget) : FiniteStoppedPath attempt where
  baseStepBudget := budget
  errorStepCoefficient := path.errorStepCoefficient
  baseStepBudget_nonneg := path.baseStepBudget_nonneg.trans hle
  errorStepCoefficient_nonneg := path.errorStepCoefficient_nonneg
  pathwise_baseStepEnergy_le ω :=
    (path.pathwise_baseStepEnergy_le ω).trans (add_le_add hle le_rfl)

/-- A pathwise finite telescope integrates to the
corresponding stopped base-step energy inequality. -/
theorem FiniteStoppedPath.baseStepEnergy_le
    (path : FiniteStoppedPath attempt) :
    stoppedBaseStepEnergy attempt ≤
      path.baseStepBudget + path.errorStepCoefficient *
        stoppedGradientErrorEnergy attempt := by
  have hleft := integrable_pathwiseBaseStepEnergy attempt
  have herror := integrable_pathwiseGradientErrorEnergy attempt
  have hright : Integrable
      (fun ω ↦ path.baseStepBudget + path.errorStepCoefficient *
        pathwiseGradientErrorEnergy attempt ω) P :=
    (integrable_const _).add (herror.const_mul _)
  calc
    stoppedBaseStepEnergy attempt =
        ∫ ω, pathwiseBaseStepEnergy attempt ω ∂P :=
      (integral_pathwiseBaseStepEnergy attempt).symm
    _ ≤ ∫ ω, path.baseStepBudget + path.errorStepCoefficient *
        pathwiseGradientErrorEnergy attempt ω ∂P :=
      integral_mono hleft hright path.pathwise_baseStepEnergy_le
    _ = path.baseStepBudget + path.errorStepCoefficient *
        stoppedGradientErrorEnergy attempt := by
      rw [integral_add (integrable_const _)
          (herror.const_mul path.errorStepCoefficient), integral_const_mul,
        integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
        one_smul, integral_pathwiseGradientErrorEnergy]

/-- A stopped-path witness supplies samplewise Lyapunov descent data on a nonempty
active prefix. Its step and error energies agree with the stopped integrands on
that prefix, and the integrands vanish on the absorbing tail through the horizon. -/
structure StoppedPathWitness
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    where
  /-- The active prefix length, possibly depending on the sample path. -/
  prefixLength : Ω → ℕ
  /-- The initialized state belongs to the active prefix. -/
  prefixLength_pos : ∀ omega, 1 ≤ prefixLength omega
  /-- The active prefix is bounded by the prescribed horizon. -/
  prefixLength_le : ∀ omega, prefixLength omega ≤ K
  /-- The abstract Lyapunov data on each active prefix. -/
  data : ∀ omega,
    PrefixLyapunovData (h := h) (params := params) (prefixLength omega)
  /-- Prefix step energies are the stopped active base-step squares. -/
  stepEnergy_eq_active :
    ∀ (omega : Ω) (k : ℕ), k < prefixLength omega →
      (data omega).stepEnergy k =
        activeBaseStepIntegrand attempt k omega
  /-- Prefix error energies are the stopped active estimator-error squares. -/
  errorEnergy_eq_active :
    ∀ (omega : Ω) (k : ℕ), k < prefixLength omega →
      (data omega).errorEnergy k =
        activeGradientErrorIntegrand attempt k omega
  /-- The padded base-step energy vanishes after the active prefix. -/
  inactive_step_zero :
    ∀ (omega : Ω) (k : ℕ), prefixLength omega ≤ k → k < K →
      activeBaseStepIntegrand attempt k omega = 0
  /-- The padded estimator-error energy vanishes after the active prefix. -/
  inactive_error_zero :
    ∀ (omega : Ω) (k : ℕ), prefixLength omega ≤ k → k < K →
      activeGradientErrorIntegrand attempt k omega = 0
  /-- The index-zero active step is bounded by the localization radius. -/
  initial_step_bound :
    ∀ omega, (data omega).stepEnergy 0 ≤ (params.delta : ℝ) ^ 2
  /-- The canonical initial allowance is nonnegative. -/
  initial_budget_nonneg : 0 ≤ initialStepBound h params

namespace StoppedPathWitness

variable (witness : StoppedPathWitness attempt)

/-- The stopped base-step sum equals the witness’s active-prefix step-energy sum
because the integrand vanishes on the remaining horizon. -/
theorem baseStep_sum_eq_prefix (omega : Ω) :
    (∑ k ∈ Finset.range K, activeBaseStepIntegrand attempt k omega) =
      ∑ k ∈ Finset.range (witness.prefixLength omega),
        (witness.data omega).stepEnergy k := by
  have hsubset : Finset.range (witness.prefixLength omega) ⊆ Finset.range K := by
    intro k hk
    exact Finset.mem_range.mpr (Nat.lt_of_lt_of_le
      (Finset.mem_range.mp hk) (witness.prefixLength_le omega))
  have hactive :
      (∑ k ∈ Finset.range (witness.prefixLength omega),
          activeBaseStepIntegrand attempt k omega) =
        ∑ k ∈ Finset.range K, activeBaseStepIntegrand attempt k omega :=
    Finset.sum_subset hsubset (fun k hkK hkPrefix ↦ by
      apply witness.inactive_step_zero omega k
      · exact Nat.not_lt.mp (by
          intro hkLength
          exact hkPrefix (Finset.mem_range.mpr hkLength))
      · exact Finset.mem_range.mp hkK)
  have hdata :
      (∑ k ∈ Finset.range (witness.prefixLength omega),
          (witness.data omega).stepEnergy k) =
        ∑ k ∈ Finset.range (witness.prefixLength omega),
          activeBaseStepIntegrand attempt k omega := by
    apply Finset.sum_congr rfl
    intro k hk
    exact witness.stepEnergy_eq_active omega k (Finset.mem_range.mp hk)
  exact hactive.symm.trans hdata.symm

/-- The stopped estimator-error sum equals the witness’s active-prefix error-energy
sum because the integrand vanishes on the remaining horizon. -/
theorem error_sum_eq_prefix (omega : Ω) :
    (∑ k ∈ Finset.range K, activeGradientErrorIntegrand attempt k omega) =
      ∑ k ∈ Finset.range (witness.prefixLength omega),
        (witness.data omega).errorEnergy k := by
  have hsubset : Finset.range (witness.prefixLength omega) ⊆ Finset.range K := by
    intro k hk
    exact Finset.mem_range.mpr (Nat.lt_of_lt_of_le
      (Finset.mem_range.mp hk) (witness.prefixLength_le omega))
  have hactive :
      (∑ k ∈ Finset.range (witness.prefixLength omega),
          activeGradientErrorIntegrand attempt k omega) =
        ∑ k ∈ Finset.range K, activeGradientErrorIntegrand attempt k omega :=
    Finset.sum_subset hsubset (fun k hkK hkPrefix ↦ by
      apply witness.inactive_error_zero omega k
      · exact Nat.not_lt.mp (by
          intro hkLength
          exact hkPrefix (Finset.mem_range.mpr hkLength))
      · exact Finset.mem_range.mp hkK)
  have hdata :
      (∑ k ∈ Finset.range (witness.prefixLength omega),
          (witness.data omega).errorEnergy k) =
        ∑ k ∈ Finset.range (witness.prefixLength omega),
          activeGradientErrorIntegrand attempt k omega := by
    apply Finset.sum_congr rfl
    intro k hk
    exact witness.errorEnergy_eq_active omega k (Finset.mem_range.mp hk)
  exact hactive.symm.trans hdata.symm

/-- A stopped-path witness bounds each sample’s base-step energy by the corrected
initial allowance plus the corrected coefficient times its gradient-error energy. -/
theorem pathwise_baseStepEnergy_le
    (witness : StoppedPathWitness attempt) (omega : Ω) :
    pathwiseBaseStepEnergy attempt omega ≤
      initialStepBound h params + errorStepConstant h params *
        pathwiseGradientErrorEnergy attempt omega := by
  have herror_nonneg : ∀ k < witness.prefixLength omega,
      0 ≤ (witness.data omega).errorEnergy k := by
    intro k hk
    rw [witness.errorEnergy_eq_active omega k hk]
    exact activeGradientErrorIntegrand_nonneg attempt k omega
  have hprefix :=
    PrefixLyapunovData.sum_stepEnergy_le (witness.data omega)
      (witness.prefixLength_pos omega) herror_nonneg
      (witness.initial_step_bound omega)
  change (∑ k ∈ Finset.range K, activeBaseStepIntegrand attempt k omega) ≤
    initialStepBound h params + errorStepConstant h params *
      ∑ k ∈ Finset.range K, activeGradientErrorIntegrand attempt k omega
  rw [witness.baseStep_sum_eq_prefix omega,
    witness.error_sum_eq_prefix omega]
  exact hprefix

end StoppedPathWitness

/-- The finite stopped path defined by the witness’s pointwise energy estimate
with the corrected initial allowance and error coefficient. -/
noncomputable def StoppedPathWitness.toPath (witness : StoppedPathWitness attempt) :
    FiniteStoppedPath attempt where
  baseStepBudget := initialStepBound h params
  errorStepCoefficient := errorStepConstant h params
  baseStepBudget_nonneg := witness.initial_budget_nonneg
  errorStepCoefficient_nonneg := (errorStepConstant_pos h params).le
  pathwise_baseStepEnergy_le := witness.pathwise_baseStepEnergy_le

namespace StoppedPathWitness

/-- A stopped-path witness gives a finite stopped path with exactly the
corrected initial budget and error coefficient. -/
theorem exists_path (witness : StoppedPathWitness attempt) :
    ∃ path : FiniteStoppedPath attempt,
      path.baseStepBudget = initialStepBound h params ∧
        path.errorStepCoefficient = errorStepConstant h params :=
  ⟨witness.toPath, rfl, rfl⟩

end StoppedPathWitness

/-! The aggregate energy coupling bounds estimator error by corrected
    displacement, then bounds corrected displacement by the base-step energy.
    The inequalities apply independently of how the sample recursion is realized. -/

/-- Bounds relating the stopped estimator, corrected-displacement, and base-step energies. -/
structure FiniteStoppedEnergyCoupling
    (path : FiniteStoppedPath attempt) where
  /-- The refresh-block estimator allowance. -/
  gradientErrorBudget : ℝ
  /-- The displacement coefficient in the estimator recursion. -/
  displacementErrorCoefficient : ℝ
  /-- The estimator allowance is nonnegative. -/
  gradientErrorBudget_nonneg : 0 ≤ gradientErrorBudget
  /-- The displacement coefficient is nonnegative. -/
  displacementErrorCoefficient_nonneg : 0 ≤ displacementErrorCoefficient
  /-- The stopped estimator energy obeys the refresh-block recursion. -/
  gradientErrorEnergy_le :
    stoppedGradientErrorEnergy attempt ≤ gradientErrorBudget +
      displacementErrorCoefficient * stoppedDisplacementEnergy attempt
  /-- The stopped displacement energy is controlled by the base-step energy. -/
  displacementEnergy_le :
    stoppedDisplacementEnergy attempt ≤
      displacementFactor h params.delta ^ 2 * stoppedBaseStepEnergy attempt

/-- A direct bound on stopped estimator energy by a refresh-block allowance
and a nonnegative multiple of stopped base-step energy. -/
structure FiniteStoppedEnergyCouplingData
    (path : FiniteStoppedPath attempt) where
  /-- The refresh-block error allowance. -/
  errorBudget : ℝ
  /-- The coefficient from base-step energy to estimator energy. -/
  errorBaseCoefficient : ℝ
  /-- The error allowance is nonnegative. -/
  errorBudget_nonneg : 0 ≤ errorBudget
  /-- The error/base coefficient is nonnegative. -/
  errorBaseCoefficient_nonneg : 0 ≤ errorBaseCoefficient
  /-- Aggregate estimator-energy inequality. -/
  errorEnergy_le :
    stoppedGradientErrorEnergy attempt ≤ errorBudget +
      errorBaseCoefficient * stoppedBaseStepEnergy attempt

/-- Eliminating corrected-displacement energy gives a direct bound on estimator
energy in terms of base-step energy. -/
noncomputable def FiniteStoppedEnergyCoupling.toData {path : FiniteStoppedPath attempt}
    (coupling : FiniteStoppedEnergyCoupling path) : FiniteStoppedEnergyCouplingData path where
  errorBudget := coupling.gradientErrorBudget
  errorBaseCoefficient := coupling.displacementErrorCoefficient *
    displacementFactor h params.delta ^ 2
  errorBudget_nonneg := coupling.gradientErrorBudget_nonneg
  errorBaseCoefficient_nonneg :=
    mul_nonneg coupling.displacementErrorCoefficient_nonneg (sq_nonneg _)
  errorEnergy_le := by
    calc
      stoppedGradientErrorEnergy attempt ≤ coupling.gradientErrorBudget +
          coupling.displacementErrorCoefficient * stoppedDisplacementEnergy attempt :=
        coupling.gradientErrorEnergy_le
      _ ≤ coupling.gradientErrorBudget + coupling.displacementErrorCoefficient *
          (displacementFactor h params.delta ^ 2 * stoppedBaseStepEnergy attempt) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left coupling.displacementEnergy_le
          coupling.displacementErrorCoefficient_nonneg)
      _ = coupling.gradientErrorBudget +
          (coupling.displacementErrorCoefficient * displacementFactor h params.delta ^ 2) *
            stoppedBaseStepEnergy attempt := by rw [mul_assoc]

/-- The feedback coefficient obtained by composing the path's estimator-to-base-step
bound and the coupling's base-step-to-estimator bound. -/
noncomputable def FiniteStoppedEnergyCouplingData.feedbackCoefficient
    {path : FiniteStoppedPath attempt} (data : FiniteStoppedEnergyCouplingData path) : ℝ :=
  path.errorStepCoefficient * data.errorBaseCoefficient

/-- The finite path and error recursion imply the
standard one-half absorption bound. -/
theorem FiniteStoppedEnergyCouplingData.errorEnergy_le_of_half
    (path : FiniteStoppedPath attempt)
    (data : FiniteStoppedEnergyCouplingData path)
    (hcontract : path.errorStepCoefficient * data.errorBaseCoefficient ≤ (1 : ℝ) / 2) :
    stoppedGradientErrorEnergy attempt ≤
      2 * (data.errorBudget + data.errorBaseCoefficient * path.baseStepBudget) := by
  have hbase := path.baseStepEnergy_le
  have herror := data.errorEnergy_le
  have hfeedback :=
    mul_le_mul_of_nonneg_left hbase data.errorBaseCoefficient_nonneg
  have herrorNonneg := stoppedGradientErrorEnergy_nonneg attempt
  have hbound : stoppedGradientErrorEnergy attempt ≤
      data.errorBudget + data.errorBaseCoefficient * path.baseStepBudget +
        (1 / 2 : ℝ) * stoppedGradientErrorEnergy attempt := by
    calc
      stoppedGradientErrorEnergy attempt ≤ data.errorBudget +
          data.errorBaseCoefficient * stoppedBaseStepEnergy attempt := herror
      _ ≤ data.errorBudget + data.errorBaseCoefficient *
          (path.baseStepBudget + path.errorStepCoefficient *
            stoppedGradientErrorEnergy attempt) :=
        add_le_add le_rfl hfeedback
      _ ≤ data.errorBudget + data.errorBaseCoefficient * path.baseStepBudget +
          (1 / 2 : ℝ) * stoppedGradientErrorEnergy attempt := by
        have hscaled := mul_le_mul_of_nonneg_right hcontract herrorNonneg
        nlinarith [hscaled]
  linarith

/-! Exit control is stated at the finite pathwise level.  The theorem below
    gives the exact Markov product inequality; converting it to a chosen
    confidence level is then a small ENNReal normalization step. -/

/-- A finite pathwise exit threshold and its energy implication. -/
structure FiniteStoppedExitControl
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) where
  /-- The error-energy threshold that every failed sample path strictly exceeds. -/
  threshold : ℝ
  /-- The threshold is strictly positive. -/
  threshold_pos : 0 < threshold
  /-- Outside the finite success event, the pathwise error energy strictly exceeds the threshold. -/
  exit_implies_energy_gt :
    ∀ ω, ω ∉ successEvent attempt →
      threshold < pathwiseGradientErrorEnergy attempt ω

/-- Lowering the exit threshold preserves the strict energy bound on failed sample
paths whenever the new threshold is positive. -/
def FiniteStoppedExitControl.withLowerThreshold (control : FiniteStoppedExitControl attempt)
    (threshold : ℝ) (hpos : 0 < threshold) (hle : threshold ≤ control.threshold) :
    FiniteStoppedExitControl attempt where
  threshold := threshold
  threshold_pos := hpos
  exit_implies_energy_gt ω hω := hle.trans_lt (control.exit_implies_energy_gt ω hω)

/-- Finite stopped exit control yields the Markov
product bound for the failure probability. -/
theorem FiniteStoppedExitControl.complement_mul_le
    (control : FiniteStoppedExitControl attempt) :
    ENNReal.ofReal control.threshold * P (successEvent attempt)ᶜ ≤
      ENNReal.ofReal (stoppedGradientErrorEnergy attempt) := by
  let g : Ω → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal (pathwiseGradientErrorEnergy attempt ω)
  have hg : Measurable g := by
    exact ENNReal.measurable_ofReal.comp
      (measurable_pathwiseGradientErrorEnergy attempt)
  have hnonneg : ∀ ω, 0 ≤ pathwiseGradientErrorEnergy attempt ω := by
    intro ω
    unfold pathwiseGradientErrorEnergy
    exact Finset.sum_nonneg fun k _hk ↦
      activeGradientErrorIntegrand_nonneg attempt k ω
  have hsubset : (successEvent attempt)ᶜ ⊆ {ω |
      ENNReal.ofReal control.threshold ≤ g ω} := by
    intro ω hω
    have hgt := control.exit_implies_energy_gt ω hω
    change ENNReal.ofReal control.threshold ≤
      ENNReal.ofReal (pathwiseGradientErrorEnergy attempt ω)
    exact ENNReal.ofReal_le_ofReal hgt.le
  have hmarkov := mul_meas_ge_le_lintegral (μ := P) hg
    (ENNReal.ofReal control.threshold)
  have hmeasure :
      ENNReal.ofReal control.threshold * P (successEvent attempt)ᶜ ≤
        ENNReal.ofReal control.threshold *
          P {ω | ENNReal.ofReal control.threshold ≤ g ω} :=
        mul_le_mul_of_nonneg_left (measure_mono hsubset) zero_le
  have hintegral : (∫⁻ ω, g ω ∂P) =
      ENNReal.ofReal (stoppedGradientErrorEnergy attempt) := by
    dsimp [g]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_pathwiseGradientErrorEnergy attempt)
      (Filter.Eventually.of_forall (fun ω ↦ hnonneg ω))]
    rw [integral_pathwiseGradientErrorEnergy]
  calc
    ENNReal.ofReal control.threshold * P (successEvent attempt)ᶜ ≤
        ENNReal.ofReal control.threshold *
          P {ω | ENNReal.ofReal control.threshold ≤ g ω} := hmeasure
    _ ≤ ∫⁻ ω, g ω ∂P := hmarkov
    _ = ENNReal.ofReal (stoppedGradientErrorEnergy attempt) := hintegral

/-- If the stopped estimator-error energy is at most `budget` and the exit threshold
is `budget / confidence` for positive `confidence`, the failure probability
is at most `ENNReal.ofReal confidence`. -/
theorem FiniteStoppedExitControl.failureProbability_le
    (control : FiniteStoppedExitControl attempt)
    (budget : ℝ) (confidence_pos : 0 < confidence)
    (threshold_eq : control.threshold = budget / confidence)
    (energy_le : stoppedGradientErrorEnergy attempt ≤ budget) :
    P (successEvent attempt)ᶜ ≤ ENNReal.ofReal confidence := by
  have hproduct :
      ENNReal.ofReal control.threshold * P (successEvent attempt)ᶜ ≤
        ENNReal.ofReal budget := by
    exact control.complement_mul_le.trans (ENNReal.ofReal_le_ofReal energy_le)
  have hthresholdNeZero : ENNReal.ofReal control.threshold ≠ 0 :=
    (ENNReal.ofReal_ne_zero_iff).2 control.threshold_pos
  have hthresholdNeTop : ENNReal.ofReal control.threshold ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  apply (ENNReal.mul_le_mul_iff_left hthresholdNeZero hthresholdNeTop).mp
  calc
    P (successEvent attempt)ᶜ * ENNReal.ofReal control.threshold =
        ENNReal.ofReal control.threshold * P (successEvent attempt)ᶜ := mul_comm _ _
    _ ≤ ENNReal.ofReal budget := hproduct
    _ = ENNReal.ofReal confidence * ENNReal.ofReal control.threshold := by
      rw [mul_comm, threshold_eq, ENNReal.ofReal_div_of_pos confidence_pos,
        ENNReal.div_mul_cancel
          ((ENNReal.ofReal_ne_zero_iff).2 confidence_pos) ENNReal.ofReal_ne_top]

/-- If the stopped estimator-error energy is at most `budget` and the exit threshold
is `budget / confidence` for positive `confidence`, the success probability
is at least `ENNReal.ofReal (1 - confidence)`. -/
theorem FiniteStoppedExitControl.successProbability_lower
    (control : FiniteStoppedExitControl attempt)
    (budget : ℝ) (confidence_pos : 0 < confidence)
    (threshold_eq : control.threshold = budget / confidence)
    (energy_le : stoppedGradientErrorEnergy attempt ≤ budget) :
    ENNReal.ofReal (1 - confidence) ≤ P (successEvent attempt) := by
  have hfailure := control.failureProbability_le budget confidence_pos
    threshold_eq energy_le
  have hsuccess :
      P (successEvent attempt) = 1 - P (successEvent attempt)ᶜ := by
    have hcomplement := prob_compl_eq_one_sub₀ (μ := P)
      (measurableSet_successEvent attempt).compl.nullMeasurableSet
    simpa only [compl_compl] using hcomplement
  rw [hsuccess, ENNReal.ofReal_sub 1 confidence_pos.le, ENNReal.ofReal_one]
  exact tsub_le_tsub_left hfailure 1

end StoppedAttemptAnalysis

end LALM.Correction

end

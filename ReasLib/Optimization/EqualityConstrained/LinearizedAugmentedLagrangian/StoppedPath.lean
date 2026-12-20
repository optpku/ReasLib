/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.PrefixLyapunov
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedEnergy
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedPrefix
import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedEstimatorRecursion
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Positivity

/-!
# Lyapunov estimates for finite stopped LALM paths

A stopped path witness identifies the pathwise sums of squared steps and clipped
estimator errors with the corresponding sums over the active prefix. A Lyapunov
telescope bounds the step sum by an initial budget plus a multiple of the error
sum, and integration gives the same bound for the expected energies.

If an exit forces the pathwise error energy above a positive threshold, Markov's
inequality bounds the failure probability by the expected error energy divided by
that threshold.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace LALM.FiniteStopped.StoppedAttemptAnalysis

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
variable {Q B b : ℕ+} {confidence : ℝ} {K : ℕ}
variable {X : Set (EuclideanSpace ℝ (Fin n))}
variable {attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X}

/-- The finite pathwise base-step energy is integrable under the stopped prefix invariant. -/
theorem integrable_pathwiseBaseStepEnergy
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (invariant : FiniteStoppedPrefixInvariant attempt) :
    Integrable (pathwiseBaseStepEnergy attempt) P := by
  unfold pathwiseBaseStepEnergy
  exact integrable_finsetSum (Finset.range K) fun k _hk ↦
    integrable_activeBaseStepMeanSquare attempt invariant k

/-- Under the stopped prefix invariant, integrating the finite pathwise base-step
energy recovers the stopped base-step energy. -/
theorem integral_pathwiseBaseStepEnergy
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (invariant : FiniteStoppedPrefixInvariant attempt) :
    (∫ omega, pathwiseBaseStepEnergy attempt omega ∂P) =
      stoppedBaseStepEnergy attempt := by
  unfold pathwiseBaseStepEnergy stoppedBaseStepEnergy
    activeBaseStepMeanSquare
  rw [integral_finsetSum (Finset.range K)
    (fun k _hk ↦ integrable_activeBaseStepMeanSquare attempt invariant k)]

/-- A finite stopped base path records the prefix invariant and a samplewise
Lyapunov telescope bounding base-step energy by a nonnegative budget plus
a nonnegative multiple of clipped-estimator error energy. -/
structure FiniteStoppedPath
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    where
  /-- The actual prefix invariant used by the telescope. -/
  invariant : FiniteStoppedPrefixInvariant attempt
  /-- The deterministic allowance for active base-step energy. -/
  baseStepBudget : ℝ
  /-- The coefficient multiplying pathwise estimator error. -/
  errorStepCoefficient : ℝ
  /-- The deterministic allowance is nonnegative. -/
  baseStepBudget_nonneg : 0 ≤ baseStepBudget
  /-- The telescope coefficient is nonnegative. -/
  errorStepCoefficient_nonneg : 0 ≤ errorStepCoefficient
  /-- Every sample path satisfies the active-prefix base-step telescope. -/
  pathwise_baseStepEnergy_le :
    ∀ omega, pathwiseBaseStepEnergy attempt omega ≤
      baseStepBudget + errorStepCoefficient *
        pathwiseGradientErrorEnergy attempt omega

/-- A stopped path witness identifies finite Lyapunov data with the actual
active prefix of each sample and carries the stopped prefix invariant. -/
structure StoppedPathWitness
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    where
  /-- The actual finite-prefix invariant. -/
  invariant : FiniteStoppedPrefixInvariant attempt
  /-- The active prefix length, bounded by the stopped horizon. -/
  prefixLength : Ω → ℕ
  /-- The initialized state belongs to the active prefix. -/
  prefixLength_pos : ∀ omega, 1 ≤ prefixLength omega
  /-- The active prefix is bounded by the prescribed horizon. -/
  prefixLength_le : ∀ omega, prefixLength omega ≤ K
  /-- The Lyapunov data on each actual active prefix. -/
  data : ∀ omega,
    LALM.Base.PrefixLyapunovData (h := h) (params := params) (prefixLength omega)
  /-- Prefix step energies are the actual stopped base-step squares. -/
  stepEnergy_eq_active :
    ∀ (omega : Ω) (k : ℕ), k < prefixLength omega →
      (data omega).stepEnergy k = activeBaseStepIntegrand attempt k omega
  /-- Prefix error energies are the actual stopped estimator-error squares. -/
  errorEnergy_eq_active :
    ∀ (omega : Ω) (k : ℕ), k < prefixLength omega →
      (data omega).errorEnergy k = activeGradientErrorIntegrand attempt k omega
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
  initial_budget_nonneg :
    0 ≤ LALM.Base.initialStepBound h params

namespace StoppedPathWitness

variable (witness : StoppedPathWitness attempt)

/-- The stopped base-step sum equals the witnessed active-prefix sum at each sample. -/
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

/-- The stopped clipped-estimator error sum equals the witnessed active-prefix
sum at each sample. -/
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

/-- The witnessed Lyapunov descent bounds the stopped base-step energy at each
sample by the initial allowance plus the weighted clipped-estimator error energy. -/
theorem pathwise_baseStepEnergy_le
    (witness : StoppedPathWitness attempt) (omega : Ω) :
    pathwiseBaseStepEnergy attempt omega ≤
      LALM.Base.initialStepBound h params +
        LALM.Base.errorStepConstant h params *
          pathwiseGradientErrorEnergy attempt omega := by
  have herror_nonneg : ∀ k < witness.prefixLength omega,
      0 ≤ (witness.data omega).errorEnergy k := by
    intro k hk
    rw [witness.errorEnergy_eq_active omega k hk]
    exact activeGradientErrorIntegrand_nonneg attempt k omega
  have hprefix :=
    LALM.Base.PrefixLyapunovData.sum_stepEnergy_le (witness.data omega)
      (witness.prefixLength_pos omega) herror_nonneg
      (witness.initial_step_bound omega)
  change (∑ k ∈ Finset.range K, activeBaseStepIntegrand attempt k omega) ≤
    LALM.Base.initialStepBound h params +
      LALM.Base.errorStepConstant h params *
        ∑ k ∈ Finset.range K, activeGradientErrorIntegrand attempt k omega
  rw [witness.baseStep_sum_eq_prefix omega,
    witness.error_sum_eq_prefix omega]
  exact hprefix

/-- The stopped base path with the witness's prefix invariant, the deterministic
initial step allowance and the weighted clipped-estimator error bound. -/
noncomputable def toPath (witness : StoppedPathWitness attempt) :
    FiniteStoppedPath attempt where
  invariant := witness.invariant
  baseStepBudget := LALM.Base.initialStepBound h params
  errorStepCoefficient := LALM.Base.errorStepConstant h params
  baseStepBudget_nonneg := witness.initial_budget_nonneg
  errorStepCoefficient_nonneg := by
    rw [LALM.Base.errorStepConstant_def, LALM.Base.lyapunovErrorConstant_def,
      LALM.multiplierErrorConstant_def]
    positivity
  pathwise_baseStepEnergy_le := witness.pathwise_baseStepEnergy_le

/-- A stopped path witness yields a finite stopped path with the deterministic
initial allowance and error coefficient. -/
theorem exists_path (witness : StoppedPathWitness attempt) :
    ∃ path : FiniteStoppedPath attempt,
      path.baseStepBudget = LALM.Base.initialStepBound h params ∧
        path.errorStepCoefficient = LALM.Base.errorStepConstant h params :=
  ⟨witness.toPath, rfl, rfl⟩

end StoppedPathWitness

/-- A larger base-step budget preserves the samplewise telescope with the same
prefix invariant and error coefficient. -/
def FiniteStoppedPath.withLargerBudget (path : FiniteStoppedPath attempt)
    (budget : ℝ) (hle : path.baseStepBudget ≤ budget) : FiniteStoppedPath attempt where
  invariant := path.invariant
  baseStepBudget := budget
  errorStepCoefficient := path.errorStepCoefficient
  baseStepBudget_nonneg := path.baseStepBudget_nonneg.trans hle
  errorStepCoefficient_nonneg := path.errorStepCoefficient_nonneg
  pathwise_baseStepEnergy_le omega :=
    (path.pathwise_baseStepEnergy_le omega).trans (add_le_add hle le_rfl)

/-- The samplewise Lyapunov telescope bounds the stopped base-step energy by
the budget plus the error coefficient times the stopped estimator-error energy. -/
theorem FiniteStoppedPath.baseStepEnergy_le
    (path : FiniteStoppedPath attempt) :
    stoppedBaseStepEnergy attempt ≤
      path.baseStepBudget + path.errorStepCoefficient *
        stoppedGradientErrorEnergy attempt := by
  have hleft := integrable_pathwiseBaseStepEnergy attempt path.invariant
  have herror := integrable_pathwiseGradientErrorEnergy attempt
  have hright : Integrable
      (fun omega ↦ path.baseStepBudget + path.errorStepCoefficient *
        pathwiseGradientErrorEnergy attempt omega) P :=
    (integrable_const _).add (herror.const_mul _)
  calc
    stoppedBaseStepEnergy attempt =
        ∫ omega, pathwiseBaseStepEnergy attempt omega ∂P :=
      (integral_pathwiseBaseStepEnergy attempt path.invariant).symm
    _ ≤ ∫ omega, path.baseStepBudget + path.errorStepCoefficient *
        pathwiseGradientErrorEnergy attempt omega ∂P :=
      integral_mono hleft hright path.pathwise_baseStepEnergy_le
    _ = path.baseStepBudget + path.errorStepCoefficient *
        stoppedGradientErrorEnergy attempt := by
      rw [integral_add (integrable_const _)
          (herror.const_mul path.errorStepCoefficient), integral_const_mul,
        integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
        one_smul, integral_pathwiseGradientErrorEnergy]

/-! Exit control is kept as a path-indexed interface.  The strict inequality
    is the exact finite first-exit implication used by Markov's estimate. -/

/-- A finite stopped path has exit control at a positive threshold if every sample
outside the success event has clipped-estimator error energy strictly above it. -/
structure FiniteStoppedExitControl
    (path : FiniteStoppedPath attempt) where
  /-- The error-energy threshold at which finite localization failure is known. -/
  threshold : ℝ
  /-- The threshold is strictly positive. -/
  threshold_pos : 0 < threshold
  /-- Leaving the finite success event forces the threshold energy. -/
  exit_implies_energy_gt :
    ∀ omega, omega ∉ attempt.successEvent →
      threshold < pathwiseGradientErrorEnergy attempt omega

/-- A positive threshold at most the current threshold preserves strict error-energy
exceedance outside the success event for the same stopped path. -/
def FiniteStoppedExitControl.withLowerThreshold {path : FiniteStoppedPath attempt}
    (control : FiniteStoppedExitControl path)
    (threshold : ℝ) (hpos : 0 < threshold) (hle : threshold ≤ control.threshold) :
    FiniteStoppedExitControl path where
  threshold := threshold
  threshold_pos := hpos
  exit_implies_energy_gt omega homega :=
    hle.trans_lt (control.exit_implies_energy_gt omega homega)

/-- The exit threshold times the probability of failure is bounded by the stopped
clipped-estimator error energy, in the extended nonnegative reals. -/
theorem FiniteStoppedExitControl.complement_mul_le
    (path : FiniteStoppedPath attempt)
    (control : FiniteStoppedExitControl path) :
    ENNReal.ofReal control.threshold * P (attempt.successEvent)ᶜ ≤
      ENNReal.ofReal (stoppedGradientErrorEnergy attempt) := by
  let g : Ω → ℝ≥0∞ := fun omega ↦
    ENNReal.ofReal (pathwiseGradientErrorEnergy attempt omega)
  have hg : Measurable g := by
    exact ENNReal.measurable_ofReal.comp
      (measurable_pathwiseGradientErrorEnergy attempt)
  have hsubset : (attempt.successEvent)ᶜ ⊆ {omega |
      ENNReal.ofReal control.threshold ≤ g omega} := by
    intro omega homega
    have hgt := control.exit_implies_energy_gt omega homega
    change ENNReal.ofReal control.threshold ≤
      ENNReal.ofReal (pathwiseGradientErrorEnergy attempt omega)
    exact ENNReal.ofReal_le_ofReal hgt.le
  have hmarkov := mul_meas_ge_le_lintegral (μ := P) hg
    (ENNReal.ofReal control.threshold)
  have hmeasure :
      ENNReal.ofReal control.threshold * P (attempt.successEvent)ᶜ ≤
        ENNReal.ofReal control.threshold *
          P {omega | ENNReal.ofReal control.threshold ≤ g omega} :=
    mul_le_mul_of_nonneg_left (measure_mono hsubset) zero_le
  have hintegral : (∫⁻ omega, g omega ∂P) =
      ENNReal.ofReal (stoppedGradientErrorEnergy attempt) := by
    dsimp [g]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_pathwiseGradientErrorEnergy attempt)
      (Filter.Eventually.of_forall (fun omega ↦
        pathwiseGradientErrorEnergy_nonneg attempt omega))]
    rw [integral_pathwiseGradientErrorEnergy]
  calc
    ENNReal.ofReal control.threshold * P (attempt.successEvent)ᶜ ≤
        ENNReal.ofReal control.threshold *
          P {omega | ENNReal.ofReal control.threshold ≤ g omega} := hmeasure
    _ ≤ ∫⁻ omega, g omega ∂P := hmarkov
    _ = ENNReal.ofReal (stoppedGradientErrorEnergy attempt) := hintegral

/-- If the stopped clipped-estimator error energy is at most `budget` and the
exit threshold is `budget / confidence` for positive `confidence`, the finite
failure probability is at most `ENNReal.ofReal confidence`. -/
theorem FiniteStoppedExitControl.failureProbability_le
    (path : FiniteStoppedPath attempt)
    (control : FiniteStoppedExitControl path)
    (budget : ℝ) (confidence_pos : 0 < confidence)
    (threshold_eq : control.threshold = budget / confidence)
    (energy_le : stoppedGradientErrorEnergy attempt ≤ budget) :
    P (attempt.successEvent)ᶜ ≤ ENNReal.ofReal confidence := by
  have hproduct :
      ENNReal.ofReal control.threshold * P (attempt.successEvent)ᶜ ≤
        ENNReal.ofReal budget := by
    exact control.complement_mul_le.trans (ENNReal.ofReal_le_ofReal energy_le)
  have hthresholdNeZero : ENNReal.ofReal control.threshold ≠ 0 :=
    (ENNReal.ofReal_ne_zero_iff).2 control.threshold_pos
  have hthresholdNeTop : ENNReal.ofReal control.threshold ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  apply (ENNReal.mul_le_mul_iff_left hthresholdNeZero hthresholdNeTop).mp
  calc
    P (attempt.successEvent)ᶜ * ENNReal.ofReal control.threshold =
        ENNReal.ofReal control.threshold * P (attempt.successEvent)ᶜ :=
      mul_comm _ _
    _ ≤ ENNReal.ofReal budget := hproduct
    _ = ENNReal.ofReal confidence * ENNReal.ofReal control.threshold := by
      rw [mul_comm, threshold_eq, ENNReal.ofReal_div_of_pos confidence_pos,
        ENNReal.div_mul_cancel
          ((ENNReal.ofReal_ne_zero_iff).2 confidence_pos) ENNReal.ofReal_ne_top]

/-- If the stopped clipped-estimator error energy is at most `budget` and the
exit threshold is `budget / confidence` for positive `confidence`, the finite
success probability is at least `ENNReal.ofReal (1 - confidence)`. -/
theorem FiniteStoppedExitControl.successProbability_lower
    (path : FiniteStoppedPath attempt)
    (control : FiniteStoppedExitControl path)
    (budget : ℝ) (confidence_pos : 0 < confidence)
    (threshold_eq : control.threshold = budget / confidence)
    (energy_le : stoppedGradientErrorEnergy attempt ≤ budget) :
    ENNReal.ofReal (1 - confidence) ≤ P (attempt.successEvent) := by
  have hfailure := control.failureProbability_le path budget confidence_pos
    threshold_eq energy_le
  have hsuccess :
      P (attempt.successEvent) = 1 - P (attempt.successEvent)ᶜ := by
    have hcomplement := prob_compl_eq_one_sub₀ (μ := P)
      (attempt.measurableSet_successEvent.compl.nullMeasurableSet)
    simpa only [compl_compl] using hcomplement
  rw [hsuccess, ENNReal.ofReal_sub 1 confidence_pos.le, ENNReal.ofReal_one]
  exact tsub_le_tsub_left hfailure 1

end LALM.FiniteStopped.StoppedAttemptAnalysis

end

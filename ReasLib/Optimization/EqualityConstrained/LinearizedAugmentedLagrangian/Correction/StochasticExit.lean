/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.LocalizedEstimatorBounds
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionStoppedEnergy
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionStochasticLocalization
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionStochasticSchedule
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionPathEnergy
public import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exit probability for scheduled corrected LALM attempts

The corrected SPIDER schedule bounds the expected sums of squared estimation
errors and squared base steps over the active prefix. At the first localization
exit, Lyapunov control and sublevel containment force the accumulated squared
estimation error above the error allowance divided by confidence.

Markov's inequality bounds the probability of exit by the horizon by
`confidence`. The complementary survival probability is at least
`1 - confidence`.
-/

public section

open Filter MeasureTheory Topology
open scoped BigOperators ENNReal InnerProductSpace LALM NNReal

namespace LALM.Correction

universe u v

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
namespace StochasticRun

open SPIDER.Correction

variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : Parameters h x₀ multiplier₀}

namespace Localization

namespace RegionCondition

/-- Corrected localization makes the initial
potential exceed the corrected Lyapunov lower bound. -/
private lemma initialPotentialGap_nonneg
    (confidence : ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) :
    0 ≤ initialPotentialBound h params - lyapunovLowerBound h params := by
  -- Transport the initial point through the corrected closed localization buffer.
  have hx₀ : x₀ ∈ h.region :=
    h_region.thickening_subset (Metric.self_subset_cthickening X initial_mem)
  have hobjective : h.objectiveLower ≤ f x₀ := h.objectiveLower_le x₀ hx₀
  -- Every correction in the displayed potential and lower bound is nonnegative.
  have hmultiplierConstant :
      0 ≤ multiplierPrimalConstant h params.delta params.beta params.rho
        params.multiplierBound := by
    rw [multiplierPrimalConstant_def]
    positivity
  have hrho : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  have hdisplacement : 0 ≤ displacementFactor h params.delta := by
    rw [displacementFactor_def, stepConstant_def]
    positivity
  have hgradientTerm :
      0 ≤ (h.gradientBound : ℝ) * displacementFactor h params.delta *
        params.delta := by
    positivity
  have hmultiplierTerm :
      0 ≤ 4 * (params.multiplierBound : ℝ) ^ 2 / params.rho := by
    positivity
  have hcorrectionTerm :
      0 ≤ (multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) * (params.delta : ℝ) ^ 2 :=
    mul_nonneg (div_nonneg hmultiplierConstant hrho.le) (sq_nonneg _)
  have hlowerCorrection :
      0 ≤ (params.multiplierBound : ℝ) ^ 2 / (2 * params.rho) := by
    positivity
  rw [initialPotentialBound_def, lyapunovLowerBound_def]
  linarith

/-- Corrected localization gives a strictly positive
initial stopped-step allowance. -/
private lemma initialStepBound_pos
    (confidence : ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) :
    0 < initialStepBound h params := by
  -- The positive radius term dominates the nonnegative initial potential gap.
  have hgap := initialPotentialGap_nonneg confidence X initial_mem h_region
  have hdelta : 0 < (params.delta : ℝ) := params.spec.1.1
  have hbeta : 0 < (params.beta : ℝ) := params.spec.1.2.1
  rw [initialStepBound_def]
  positivity

end RegionCondition

/-- The corrected SPIDER schedule bounds both stopped
estimator-error and stopped base-step energies by their canonical allowances. -/
theorem scheduledStoppedEnergyBounds
    (K : ℕ) (hK : 2 ≤ K) (confidence : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (run : ScheduledRun h oracle ℙ x₀ multiplier₀ params K)
    (h_region : RegionCondition h oracle params confidence X) :
    stoppedGradientErrorEnergy run X K ≤ errorAverageConstant h oracle params ∧
      stoppedBaseStepEnergy run X K ≤ stepAverageConstant h oracle params := by
  -- Specialize the two owner inequalities without unfolding either stopped energy.
  have hsteps := stoppedBaseStepEnergy_le K hK X hX initial_mem run h_region
  have herrors := stoppedGradientErrorEnergy_le_baseStep run X hX initial_mem h_region K
  rw [SPIDER.refreshBatchSize_coe K hK] at herrors
  have hKreal : 0 < (K : ℝ) := by positivity
  have hKzero : (K : ℝ) ≠ 0 := hKreal.ne'
  have hvariance :
      (K : ℝ) * oracle.noiseLevel ^ 2 / K = oracle.noiseLevel ^ 2 := by
    field_simp [hKzero]
  rw [hvariance] at herrors
  -- Record positivity once before dividing by the corrected coupling constant.
  have hDpos := LALM.Correction.errorStepConstant_pos h params
  have hDzero : errorStepConstant h params ≠ 0 := hDpos.ne'
  have hD₀pos := RegionCondition.initialStepBound_pos confidence X initial_mem h_region
  have hD₀nonneg : 0 ≤ initialStepBound h params := hD₀pos.le
  have herrorNonneg := stoppedGradientErrorEnergy_nonneg run X K
  have hcoefficientNonneg :
      0 ≤ (SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2 *
        displacementFactor h params.delta ^ 2 /
          (SPIDER.Correction.innerBatchSize h oracle params K : ℝ) := by
    positivity
  have hstepsScaled := mul_le_mul_of_nonneg_left hsteps hcoefficientNonneg
  have hcombined :
      stoppedGradientErrorEnergy run X K ≤
        oracle.noiseLevel ^ 2 +
          ((SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2 *
            displacementFactor h params.delta ^ 2 /
              (SPIDER.Correction.innerBatchSize h oracle params K : ℝ)) *
            (initialStepBound h params +
              errorStepConstant h params * stoppedGradientErrorEnergy run X K) :=
    herrors.trans (add_le_add (le_refl _) hstepsScaled)
  -- The canonical schedule certificate absorbs one half of the error energy.
  have habsorb := SPIDER.Correction.scheduledErrorStepCoefficient_le_half
    h oracle params K
  have habsorbCommuted :
      ((SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2 *
          displacementFactor h params.delta ^ 2 /
            (SPIDER.Correction.innerBatchSize h oracle params K : ℝ)) *
          errorStepConstant h params ≤ (1 : ℝ) / 2 := by
    simpa only [mul_comm] using habsorb
  have habsorbError :=
    mul_le_mul_of_nonneg_right habsorbCommuted herrorNonneg
  have hcoefficientLe :
      (SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2 *
          displacementFactor h params.delta ^ 2 /
            (SPIDER.Correction.innerBatchSize h oracle params K : ℝ) ≤
        ((1 : ℝ) / 2) / errorStepConstant h params :=
    (le_div_iff₀ hDpos).2 habsorbCommuted
  have hinitialContribution :=
    mul_le_mul_of_nonneg_right hcoefficientLe hD₀nonneg
  have hinitialNormalized :
      ((SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2 *
          displacementFactor h params.delta ^ 2 /
            (SPIDER.Correction.innerBatchSize h oracle params K : ℝ)) *
          initialStepBound h params ≤
        initialStepBound h params / (2 * errorStepConstant h params) := by
    calc
      ((SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2 *
          displacementFactor h params.delta ^ 2 /
            (SPIDER.Correction.innerBatchSize h oracle params K : ℝ)) *
          initialStepBound h params ≤
          ((1 : ℝ) / 2) / errorStepConstant h params *
            initialStepBound h params := hinitialContribution
      _ = initialStepBound h params / (2 * errorStepConstant h params) := by
        field_simp [hDzero]
  have hbound :
      stoppedGradientErrorEnergy run X K ≤
        oracle.noiseLevel ^ 2 +
          initialStepBound h params / (2 * errorStepConstant h params) +
          (1 / 2 : ℝ) * stoppedGradientErrorEnergy run X K := by
    calc
      stoppedGradientErrorEnergy run X K ≤
          oracle.noiseLevel ^ 2 +
            ((SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2 *
              displacementFactor h params.delta ^ 2 /
                (SPIDER.Correction.innerBatchSize h oracle params K : ℝ)) *
              (initialStepBound h params +
                errorStepConstant h params * stoppedGradientErrorEnergy run X K) :=
        hcombined
      _ = oracle.noiseLevel ^ 2 +
          ((SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2 *
            displacementFactor h params.delta ^ 2 /
              (SPIDER.Correction.innerBatchSize h oracle params K : ℝ)) *
            initialStepBound h params +
          (((SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2 *
            displacementFactor h params.delta ^ 2 /
              (SPIDER.Correction.innerBatchSize h oracle params K : ℝ)) *
            errorStepConstant h params) * stoppedGradientErrorEnergy run X K := by
        ring
      _ ≤ oracle.noiseLevel ^ 2 +
          initialStepBound h params / (2 * errorStepConstant h params) +
          (1 / 2 : ℝ) * stoppedGradientErrorEnergy run X K :=
        add_le_add (add_le_add (le_refl _) hinitialNormalized) habsorbError
  -- Solve the scalar inequality, then substitute it into the base-step bound.
  have hinitialDouble :
      2 * (initialStepBound h params / (2 * errorStepConstant h params)) =
        initialStepBound h params / errorStepConstant h params := by
    field_simp [hDzero]
  have herrorBound :
      stoppedGradientErrorEnergy run X K ≤
        errorAverageConstant h oracle params := by
    rw [errorAverageConstant_def]
    linarith [hbound, hinitialDouble]
  have hstepBound :
      stoppedBaseStepEnergy run X K ≤ stepAverageConstant h oracle params := by
    calc
      stoppedBaseStepEnergy run X K ≤
          initialStepBound h params +
            errorStepConstant h params * stoppedGradientErrorEnergy run X K := hsteps
      _ ≤ initialStepBound h params +
          errorStepConstant h params * errorAverageConstant h oracle params :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left herrorBound hDpos.le)
      _ = stepAverageConstant h oracle params := by
        rw [errorAverageConstant_def, stepAverageConstant_def]
        field_simp [hDzero]
        ring
  exact ⟨herrorBound, hstepBound⟩

/-- The active corrected estimator-error energy through
a finite horizon, with every summand killed after localization exit. -/
private noncomputable def activeGradientErrorEnergy
    {Q B b : ℕ+}
    (run : StochasticRun h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ) (omega : Ω) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range K,
    (survivalEvent run X k).indicator
      (fun omega' ↦ ENNReal.ofReal (‖run.gradientError k omega'‖ ^ 2)) omega

/-- The real-valued active corrected estimator-error
energy corresponding to `activeGradientErrorEnergy`. -/
private noncomputable def activeGradientErrorEnergyReal
    {Q B b : ℕ+}
    (run : StochasticRun h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ) (omega : Ω) : ℝ :=
  ∑ k ∈ Finset.range K,
    (survivalEvent run X k).indicator
      (fun omega' ↦ ‖run.gradientError k omega'‖ ^ 2) omega

/-- Active corrected estimator energy is the
nonnegative-real embedding of its real-valued form. -/
private lemma activeGradientErrorEnergy_eq_ofReal
    {Q B b : ℕ+}
    (run : StochasticRun h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ) (omega : Ω) :
    activeGradientErrorEnergy run X K omega =
      ENNReal.ofReal (activeGradientErrorEnergyReal run X K omega) := by
  -- Commute `ofReal` through the finite sum after exposing each indicator.
  unfold activeGradientErrorEnergy activeGradientErrorEnergyReal
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro k hk
    by_cases hactive : omega ∈ survivalEvent run X k
    · simp only [Set.indicator_of_mem hactive]
    · simp [hactive]
  · intro k hk
    by_cases hactive : omega ∈ survivalEvent run X k
    · simp only [Set.indicator_of_mem hactive]
      exact sq_nonneg _
    · simp [hactive]

/-- Active corrected estimator energy is almost
everywhere measurable for a measurable localization set. -/
private lemma aemeasurable_activeGradientErrorEnergy
    {Q B b : ℕ+}
    (run : StochasticRun h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (confidence : ℝ)
    (h_region : RegionCondition h oracle params confidence X) (K : ℕ) :
    AEMeasurable (activeGradientErrorEnergy run X K) ℙ := by
  -- Each term inherits measurability from its pre-exit integrability certificate.
  unfold activeGradientErrorEnergy
  have hsum : AEMeasurable
      (∑ k ∈ Finset.range K, fun omega ↦
        (survivalEvent run X k).indicator
          (fun omega' ↦ ENNReal.ofReal (‖run.gradientError k omega'‖ ^ 2)) omega) ℙ := by
    apply Finset.aemeasurable_sum
    intro k hk
    have hactive := nullMeasurableSet_survivalEvent run X hX k
    have hintegrable :=
      integrableOn_gradientErrorSquare_preExit run X hX initial_mem h_region k
    exact (aemeasurable_indicator_iff₀ hactive).mpr
      hintegrable.aemeasurable.ennreal_ofReal
  have hfun :
      (fun omega ↦
        ∑ k ∈ Finset.range K,
          (survivalEvent run X k).indicator
            (fun omega' ↦ ENNReal.ofReal (‖run.gradientError k omega'‖ ^ 2)) omega) =
        ∑ k ∈ Finset.range K, fun omega ↦
          (survivalEvent run X k).indicator
            (fun omega' ↦ ENNReal.ofReal (‖run.gradientError k omega'‖ ^ 2)) omega := by
    funext omega
    simp only [Finset.sum_apply]
  rw [hfun]
  exact hsum

/-- Integrating active corrected estimator energy
recovers the stopped estimator-error energy. -/
private lemma lintegral_activeGradientErrorEnergy
    {Q B b : ℕ+}
    (run : StochasticRun h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (confidence : ℝ)
    (h_region : RegionCondition h oracle params confidence X) (K : ℕ) :
    ∫⁻ omega, activeGradientErrorEnergy run X K omega ∂ℙ =
      ENNReal.ofReal (stoppedGradientErrorEnergy run X K) := by
  -- Exchange the finite sum with the lintegral and convert each restricted term.
  unfold activeGradientErrorEnergy
  rw [lintegral_finsetSum']
  · rw [stoppedGradientErrorEnergy_def, ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro k hk
      have hactive := nullMeasurableSet_survivalEvent run X hX k
      have hintegrable :=
        integrableOn_gradientErrorSquare_preExit run X hX initial_mem h_region k
      rw [lintegral_indicator₀ hactive]
      exact (ofReal_integral_eq_lintegral_ofReal hintegrable
        (ae_of_all _ fun omega ↦ sq_nonneg ‖run.gradientError k omega‖)).symm
    · intro k hk
      exact integral_nonneg fun omega ↦ sq_nonneg ‖run.gradientError k omega‖
  · intro k hk
    have hactive := nullMeasurableSet_survivalEvent run X hX k
    have hintegrable :=
      integrableOn_gradientErrorSquare_preExit run X hX initial_mem h_region k
    exact (aemeasurable_indicator_iff₀ hactive).mpr
      hintegrable.aemeasurable.ennreal_ofReal

/-- Markov's inequality bounds a positive active
estimator-energy threshold by the stopped expectation. -/
private lemma measure_activeGradientErrorEnergy_ge_le
    {Q B b : ℕ+}
    (run : StochasticRun h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (confidence : ℝ)
    (h_region : RegionCondition h oracle params confidence X)
    (K : ℕ) (threshold : ℝ) (threshold_pos : 0 < threshold) :
    ℙ {omega | ENNReal.ofReal threshold ≤
      activeGradientErrorEnergy run X K omega} ≤
        ENNReal.ofReal (stoppedGradientErrorEnergy run X K / threshold) := by
  -- Apply the ENNReal Markov inequality and identify its two normalization terms.
  have hmarkov := meas_ge_le_lintegral_div
    (aemeasurable_activeGradientErrorEnergy run X hX initial_mem confidence h_region K)
    ((ENNReal.ofReal_ne_zero_iff).mpr threshold_pos) ENNReal.ofReal_ne_top
  rw [lintegral_activeGradientErrorEnergy run X hX initial_mem confidence h_region K]
    at hmarkov
  rw [ENNReal.ofReal_div_of_pos threshold_pos]
  exact hmarkov

/-- The corrected scheduled estimator-error allowance
is strictly positive under localization. -/
private lemma errorAverageConstant_pos
    (confidence : ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) :
    0 < errorAverageConstant h oracle params := by
  -- Its positive initial allowance quotient is independent of the noise term.
  have hinitial := RegionCondition.initialStepBound_pos confidence X initial_mem h_region
  have hcoefficient := LALM.Correction.errorStepConstant_pos h params
  rw [errorAverageConstant_def]
  positivity

/-- The corrected Lyapunov coefficient multiplying
adjacent estimator errors is strictly positive. -/
private lemma lyapunovErrorConstant_pos :
    0 < lyapunovErrorConstant h params := by
  -- The positive inverse-`beta` term dominates the remaining nonnegative term.
  have hbeta : 0 < (params.beta : ℝ) := params.spec.1.2.1
  have hrho : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  have hmultiplierError : 0 ≤ LALM.multiplierErrorConstant h := by
    rw [LALM.multiplierErrorConstant_def]
    positivity
  rw [lyapunovErrorConstant_def]
  positivity

/-- The active prefix length is the first exit time
truncated at the requested finite horizon. -/
private noncomputable def activePrefixLength
    {Q B b : ℕ+}
    (run : StochasticRun h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ) (omega : Ω) : ℕ :=
  min K ((exitTime run X omega).untopD K)

/-- The truncated corrected active-prefix length is
positive, bounded by its horizon, and characterizes active indices. -/
private lemma activePrefixLength_spec
    {Q B b : ℕ+}
    (run : StochasticRun h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ) (hK : 1 ≤ K)
    (omega : Ω) :
    1 ≤ activePrefixLength run X K omega ∧
      activePrefixLength run X K omega ≤ K ∧
      ∀ k < K, (k < activePrefixLength run X K omega ↔
        omega ∈ survivalEvent run X k) := by
  -- Compare the natural truncation with the `WithTop`-valued hitting time.
  have hexitLower : (1 : WithTop ℕ) ≤ exitTime run X omega := by
    rw [exitTime_def]
    exact MeasureTheory.le_hittingAfter (u := run.point) (s := Xᶜ) (n := 1) omega
  have hdefaultLower : 1 ≤ (exitTime run X omega).untopD K := by
    rw [WithTop.le_untopD_iff (fun _ ↦ hK)]
    exact hexitLower
  refine ⟨(Nat.le_min).2 ⟨hK, hdefaultLower⟩, min_le_left _ _, ?_⟩
  intro k hk
  have hdefault :
      k < (exitTime run X omega).untopD K ↔
        (k : WithTop ℕ) < exitTime run X omega := by
    apply WithTop.lt_untopD_iff
    intro hexitTop
    simpa only [hexitTop, WithTop.untopD_top] using hk
  have hsurvival :
      omega ∈ survivalEvent run X k ↔
        (k : WithTop ℕ) < exitTime run X omega :=
    mem_survivalEvent_iff_lt_exitTime run X k omega
  rw [activePrefixLength, lt_min_iff, hdefault, hsurvival]
  simp only [hk, true_and]

/-- A corrected survival-indicator sum is the
ordinary sum over the truncated active prefix. -/
private lemma activePrefixSum_eq
    {Q B b : ℕ+}
    (run : StochasticRun h oracle ℙ x₀ multiplier₀ params Q B b)
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ) (hK : 1 ≤ K)
    (omega : Ω) (g : ℕ → Ω → ℝ) :
    (∑ k ∈ Finset.range K,
        (survivalEvent run X k).indicator (g k) omega) =
      ∑ k ∈ Finset.range (activePrefixLength run X K omega), g k omega := by
  -- Replace indicators by their active-index test and trim the zero tail.
  have hindicator :
      (∑ k ∈ Finset.range K,
          (survivalEvent run X k).indicator (g k) omega) =
        ∑ k ∈ Finset.range K,
          if k < activePrefixLength run X K omega then g k omega else 0 := by
    apply Finset.sum_congr rfl
    intro k hkRange
    have hk : k < K := Finset.mem_range.mp hkRange
    have hactive := (activePrefixLength_spec run X K hK omega).2.2 k hk
    by_cases hkPrefix : k < activePrefixLength run X K omega
    · rw [Set.indicator_of_mem (hactive.mp hkPrefix), if_pos hkPrefix]
    · rw [Set.indicator_of_notMem (fun hmem ↦ hkPrefix (hactive.mpr hmem)),
        if_neg hkPrefix]
  rw [hindicator]
  have hsubset :
      Finset.range (activePrefixLength run X K omega) ⊆ Finset.range K :=
    Finset.range_mono (activePrefixLength_spec run X K hK omega).2.1
  have htrimmed :
      (∑ k ∈ Finset.range (activePrefixLength run X K omega),
          if k < activePrefixLength run X K omega then g k omega else 0) =
        ∑ k ∈ Finset.range K,
          if k < activePrefixLength run X K omega then g k omega else 0 :=
    Finset.sum_subset hsubset
      (fun k _hkRange hkPrefix ↦ by
        have hkNotLt : ¬k < activePrefixLength run X K omega := by
          simpa only [Finset.mem_range] using hkPrefix
        simp only [if_neg hkNotLt])
  calc
    (∑ k ∈ Finset.range K,
        if k < activePrefixLength run X K omega then g k omega else 0) =
        ∑ k ∈ Finset.range (activePrefixLength run X K omega),
          if k < activePrefixLength run X K omega then g k omega else 0 := htrimmed.symm
    _ = ∑ k ∈ Finset.range (activePrefixLength run X K omega), g k omega := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [if_pos (Finset.mem_range.mp hk)]

/-- A bounded corrected multiplier lets the Lyapunov
rank control the objective at the same iterate. -/
private lemma objective_le_lyapunov
    {Q B b : ℕ+}
    (run : StochasticRun h oracle ℙ x₀ multiplier₀ params Q B b)
    (k : ℕ) (omega : Ω)
    (hmultiplier : ‖run.multiplier k omega‖ ≤ params.multiplierBound) :
    f (run.point k omega) ≤ run.lyapunov k omega +
      params.multiplierBound ^ 2 / (2 * params.rho) := by
  -- Complete the square in the augmented-Lagrangian constraint contribution.
  have hrho : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  have hboundNonneg : (0 : ℝ) ≤ params.multiplierBound := by positivity
  have hinner :
      -(‖run.multiplier k omega‖ * ‖c (run.point k omega)‖) ≤
        ⟪run.multiplier k omega, c (run.point k omega)⟫_ℝ :=
    neg_le_of_abs_le
      (abs_real_inner_le_norm (run.multiplier k omega) (c (run.point k omega)))
  have hyoung :
      2 * ‖c (run.point k omega)‖ * ‖run.multiplier k omega‖ ≤
        params.rho * ‖c (run.point k omega)‖ ^ 2 +
          (params.rho : ℝ)⁻¹ * ‖run.multiplier k omega‖ ^ 2 :=
    two_mul_le_add_mul_sq hrho
  have hyoungHalf :
      ‖run.multiplier k omega‖ * ‖c (run.point k omega)‖ ≤
        params.rho / 2 * ‖c (run.point k omega)‖ ^ 2 +
          ‖run.multiplier k omega‖ ^ 2 / (2 * params.rho) := by
    have htwoNonneg : (0 : ℝ) ≤ 2 := by norm_num
    have hdivided :=
      div_le_div_of_nonneg_right hyoung htwoNonneg
    calc
      ‖run.multiplier k omega‖ * ‖c (run.point k omega)‖ =
          (2 * ‖c (run.point k omega)‖ * ‖run.multiplier k omega‖) / 2 := by ring
      _ ≤ (params.rho * ‖c (run.point k omega)‖ ^ 2 +
          (params.rho : ℝ)⁻¹ * ‖run.multiplier k omega‖ ^ 2) / 2 := hdivided
      _ = params.rho / 2 * ‖c (run.point k omega)‖ ^ 2 +
          ‖run.multiplier k omega‖ ^ 2 / (2 * params.rho) := by
        field_simp [hrho.ne']
  have hmultiplierSq :
      ‖run.multiplier k omega‖ ^ 2 ≤ (params.multiplierBound : ℝ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hboundNonneg).2 hmultiplier
  have htwoPos : (0 : ℝ) < 2 := by norm_num
  have hmultiplierDiv :
      ‖run.multiplier k omega‖ ^ 2 / (2 * (params.rho : ℝ)) ≤
        (params.multiplierBound : ℝ) ^ 2 / (2 * params.rho) :=
    (div_le_div_iff_of_pos_right (mul_pos htwoPos hrho)).2 hmultiplierSq
  have hconstraintLower :
      -(params.multiplierBound ^ 2 / (2 * (params.rho : ℝ))) ≤
        ⟪run.multiplier k omega, c (run.point k omega)⟫_ℝ +
          params.rho / 2 * ‖c (run.point k omega)‖ ^ 2 := by
    linarith
  have hconstantNonneg :
      0 ≤ multiplierPrimalConstant h params.delta params.beta params.rho
        params.multiplierBound := by
    rw [multiplierPrimalConstant_def]
    positivity
  have hcorrectionNonneg :
      0 ≤ (multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) *
        ‖run.baseStep (k - 1) omega‖ ^ 2 :=
    mul_nonneg (div_nonneg hconstantNonneg hrho.le) (sq_nonneg _)
  rw [run.lyapunov_def, augmentedLagrangian_def]
  linarith

/-- A positive bounded corrected path has terminal
Lyapunov rank controlled by the initial potential and its estimator errors. -/
private lemma terminalLyapunov_le
    {Q B b : ℕ+}
    {run : StochasticRun h oracle ℙ x₀ multiplier₀ params Q B b}
    {N : ℕ} {omega : Ω} (bounds : run.BoundedAdmissiblePath N omega)
    (hN : 1 ≤ N) :
    run.lyapunov N omega ≤ initialPotentialBound h params +
      2 * lyapunovErrorConstant h params *
        ∑ k ∈ Finset.range N, ‖run.gradientError k omega‖ ^ 2 := by
  -- Sum the one-step fixed-path inequalities and telescope the Lyapunov rank.
  have hdescent :
      (∑ k ∈ Finset.Ico 1 N,
          (params.beta / 4) * ‖run.baseStep k omega‖ ^ 2) ≤
        ∑ k ∈ Finset.Ico 1 N,
          ((run.lyapunov k omega - run.lyapunov (k + 1) omega) +
            lyapunovErrorConstant h params *
              (‖run.gradientError k omega‖ ^ 2 +
                ‖run.gradientError (k - 1) omega‖ ^ 2)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkBounds := Finset.mem_Ico.mp hk
    have hstep := bounds.lyapunovDescent hkBounds.1 hkBounds.2
    linarith
  have hendpointLeft : 1 + (N - 1) = N := by omega
  have hendpointRight : N - 1 + 1 = N := by omega
  have htelescope :
      (∑ k ∈ Finset.Ico 1 N,
          (run.lyapunov k omega - run.lyapunov (k + 1) omega)) =
        run.lyapunov 1 omega - run.lyapunov N omega := by
    rw [Finset.sum_Ico_eq_sum_range]
    simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc,
      hendpointLeft, hendpointRight] using
      (Finset.sum_range_sub' (fun k ↦ run.lyapunov (k + 1) omega) (N - 1))
  have hcurrentSubset : Finset.Ico 1 N ⊆ Finset.range N := by
    intro k hk
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  have hcurrentErrors :
      (∑ k ∈ Finset.Ico 1 N, ‖run.gradientError k omega‖ ^ 2) ≤
        ∑ k ∈ Finset.range N, ‖run.gradientError k omega‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hcurrentSubset
      (fun k _ _ ↦ sq_nonneg ‖run.gradientError k omega‖)
  have hpreviousErrorEq :
      (∑ k ∈ Finset.Ico 1 N, ‖run.gradientError (k - 1) omega‖ ^ 2) =
        ∑ j ∈ Finset.range (N - 1), ‖run.gradientError j omega‖ ^ 2 := by
    rw [Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j hj
    have hindex : 1 + j - 1 = j := by omega
    rw [hindex]
  have hpreviousSubset : Finset.range (N - 1) ⊆ Finset.range N := by
    intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  have hpreviousErrors :
      (∑ k ∈ Finset.Ico 1 N, ‖run.gradientError (k - 1) omega‖ ^ 2) ≤
        ∑ k ∈ Finset.range N, ‖run.gradientError k omega‖ ^ 2 := by
    rw [hpreviousErrorEq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hpreviousSubset
      (fun k _ _ ↦ sq_nonneg ‖run.gradientError k omega‖)
  have hadjacentErrors :
      (∑ k ∈ Finset.Ico 1 N,
          (‖run.gradientError k omega‖ ^ 2 +
            ‖run.gradientError (k - 1) omega‖ ^ 2)) ≤
        2 * ∑ k ∈ Finset.range N, ‖run.gradientError k omega‖ ^ 2 := by
    rw [Finset.sum_add_distrib]
    linarith
  rw [← Finset.mul_sum, Finset.sum_add_distrib, htelescope,
    ← Finset.mul_sum] at hdescent
  have herrorCoefficientNonneg : 0 ≤ lyapunovErrorConstant h params := by
    rw [lyapunovErrorConstant_def, LALM.multiplierErrorConstant_def]
    positivity
  have herrorContribution :=
    mul_le_mul_of_nonneg_left hadjacentErrors herrorCoefficientNonneg
  have hstepContributionNonneg :
      0 ≤ (params.beta / 4) *
        ∑ k ∈ Finset.Ico 1 N, ‖run.baseStep k omega‖ ^ 2 := by
    positivity
  have hinitial := bounds.lyapunovOne_le_initialPotentialBound hN
  nlinarith

/-- Survival through a positive corrected prefix
controls its terminal objective by active estimator-error energy. -/
private lemma objectiveAtPrefixEnd_le_of_survival
    {Q B b : ℕ+}
    (N : ℕ) (hN : 1 ≤ N)
    (X : Set (EuclideanSpace ℝ (Fin n))) (initial_mem : x₀ ∈ X)
    (run : StochasticRun h oracle ℙ x₀ multiplier₀ params Q B b)
    (confidence : ℝ)
    (h_region : RegionCondition h oracle params confidence X)
    (omega : Ω) (homega : omega ∈ survivalEvent run X (N - 1)) :
    f (run.point N omega) ≤ deterministicObjectiveBound h params +
      2 * lyapunovErrorConstant h params *
        ∑ k ∈ Finset.range N, ‖run.gradientError k omega‖ ^ 2 := by
  -- Package all pre-exit bounds into the stable fixed-path interface.
  have hendpoint : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hraw := preExitPrefixBounds run X initial_mem h_region omega (N - 1) homega
  have bounds : run.BoundedAdmissiblePath N omega := by
    constructor
    · intro j hj
      have hj' : j < N - 1 + 1 := by
        simpa only [hendpoint] using hj
      exact hraw.1 j hj'
    · intro j hj
      have hj' : j < N - 1 + 1 := by
        simpa only [hendpoint] using hj
      exact hraw.2.1 j hj'
    · intro j hj
      have hj' : j ≤ N - 1 + 1 := by
        simpa only [hendpoint] using hj
      exact hraw.2.2 j hj'
  have hterminal := terminalLyapunov_le bounds hN
  have hobjective := objective_le_lyapunov run N omega
    (bounds.multiplier_le N (Nat.le_refl N))
  rw [deterministicObjectiveBound_def]
  linarith

/-- An exit by the horizon has a first corrected
iterate whose objective is controlled by active estimator errors. -/
private lemma objectiveAtExit_le
    (K : ℕ) (hK : 2 ≤ K) (confidence : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (initial_mem : x₀ ∈ X)
    (run : ScheduledRun h oracle ℙ x₀ multiplier₀ params K)
    (h_region : RegionCondition h oracle params confidence X)
    (omega : Ω) (homega : exitTime run X omega ≤ K) :
    ∃ j ∈ Set.Icc 1 K, run.point j omega ∉ X ∧
      f (run.point j omega) ≤ deterministicObjectiveBound h params +
        2 * lyapunovErrorConstant h params *
          activeGradientErrorEnergyReal run X K omega ∧
      ‖c (run.point j omega)‖ ≤
        2 * params.multiplierBound / params.rho := by
  -- Extract the finite first-exit index and the point witnessing exit.
  have hexitFinite : exitTime run X omega ≠ ⊤ := by
    intro hexitTop
    have htop : (⊤ : ℕ∞) ≤ (K : ℕ∞) := by
      simpa only [hexitTop] using homega
    exact ENat.coe_ne_top K (top_unique htop)
  have hhittingFinite :
      MeasureTheory.hittingAfter run.point Xᶜ 1 omega ≠ ⊤ := by
    intro hhittingTop
    have hexitAt := congrFun (exitTime_def run X) omega
    exact hexitFinite (hexitAt.trans hhittingTop)
  have hexitPoint :
      run.point (exitTime run X omega).untopA omega ∈ Xᶜ := by
    simpa only [exitTime_def] using
      (MeasureTheory.hittingAfter_mem_set_of_ne_top
        (u := run.point) (s := Xᶜ) (n := 1) (ω := omega) hhittingFinite)
  lift exitTime run X omega to ℕ using hexitFinite with j hj
  have hjUpper : j ≤ K := ENat.coe_le_coe.mp homega
  have hexitLower : (1 : WithTop ℕ) ≤ exitTime run X omega := by
    rw [exitTime_def]
    exact MeasureTheory.le_hittingAfter
      (u := run.point) (s := Xᶜ) (n := 1) omega
  have hjLowerTop : (1 : WithTop ℕ) ≤ (j : WithTop ℕ) :=
    hexitLower.trans_eq hj.symm
  have hjLower : 1 ≤ j := by
    exact_mod_cast hjLowerTop
  have hjOutside : run.point j omega ∉ X := by
    simpa [← ENat.some_eq_coe] using hexitPoint
  -- The predecessor of the first exit is the terminal surviving prefix.
  have hKone : 1 ≤ K := by omega
  have hactiveLength : activePrefixLength run X K omega = j := by
    rw [activePrefixLength, ← hj, untopD_coe_enat, min_eq_right hjUpper]
  have hjPredLtK : j - 1 < K := by omega
  have hjSurvival : omega ∈ survivalEvent run X (j - 1) := by
    have hspec := (activePrefixLength_spec run X K hKone omega).2.2
      (j - 1) hjPredLtK
    apply hspec.mp
    rw [hactiveLength]
    omega
  have hobjective := objectiveAtPrefixEnd_le_of_survival j hjLower X initial_mem
    run confidence h_region omega hjSurvival
  have hconstraint := constraintNorm_le_of_survival run X initial_mem h_region
    omega j hjLower hjSurvival
  have hactiveError :
      activeGradientErrorEnergyReal run X K omega =
        ∑ k ∈ Finset.range j, ‖run.gradientError k omega‖ ^ 2 := by
    unfold activeGradientErrorEnergyReal
    rw [activePrefixSum_eq run X K hKone omega
      (fun k omega' ↦ ‖run.gradientError k omega'‖ ^ 2), hactiveLength]
  refine ⟨j, ⟨hjLower, hjUpper⟩, hjOutside, ?_, hconstraint⟩
  rw [hactiveError]
  exact hobjective

/-- Exit by the horizon forces corrected active
estimator energy above the confidence-scaled scheduled allowance. -/
private lemma exit_imp_activeGradientErrorEnergy_ge
    (K : ℕ) (hK : 2 ≤ K) (confidence : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (initial_mem : x₀ ∈ X)
    (run : ScheduledRun h oracle ℙ x₀ multiplier₀ params K)
    (h_region : RegionCondition h oracle params confidence X)
    (omega : Ω) (homega : exitTime run X omega ≤ K) :
    ENNReal.ofReal (errorAverageConstant h oracle params / confidence) ≤
      activeGradientErrorEnergy run X K omega := by
  -- Compare the controlled first-exit objective with sublevel containment.
  obtain ⟨j, hj, hjOutside, hobjectiveUpper, hconstraint⟩ :=
    objectiveAtExit_le K hK confidence X initial_mem run h_region omega homega
  have hjNotSublevel : run.point j omega ∉ sublevel h oracle params confidence := by
    intro hjSublevel
    exact hjOutside (h_region.sublevel_subset hjSublevel)
  have hobjectiveLower :
      objectiveBound h oracle params confidence < f (run.point j omega) := by
    apply lt_of_not_ge
    intro hobjective
    exact hjNotSublevel
      ((mem_sublevel h oracle params confidence _).2 ⟨hobjective, hconstraint⟩)
  have hcoefficientPos : 0 < lyapunovErrorConstant h params :=
    lyapunovErrorConstant_pos
  rw [objectiveBound_def] at hobjectiveLower
  have hnormalizeErrorThreshold :
      2 * lyapunovErrorConstant h params * errorAverageConstant h oracle params /
          confidence =
        2 * lyapunovErrorConstant h params *
          (errorAverageConstant h oracle params / confidence) := by
    ring
  rw [hnormalizeErrorThreshold] at hobjectiveLower
  have hactiveLower :
      errorAverageConstant h oracle params / confidence <
        activeGradientErrorEnergyReal run X K omega := by
    nlinarith
  rw [activeGradientErrorEnergy_eq_ofReal]
  exact ENNReal.ofReal_le_ofReal hactiveLower.le

/-- Corrected localization exit by `K` has
probability at most the prescribed confidence. -/
private theorem exitProbability_le
    (K : ℕ) (hK : 2 ≤ K) (confidence : ℝ)
    (confidence_pos : 0 < confidence)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (run : ScheduledRun h oracle ℙ x₀ multiplier₀ params K)
    (h_region : RegionCondition h oracle params confidence X) :
    ℙ {omega | exitTime run X omega ≤ K} ≤ ENNReal.ofReal confidence := by
  -- Insert the first-exit energy threshold into Markov's inequality.
  have herrorPos := errorAverageConstant_pos confidence X initial_mem h_region
  have hthresholdPos :
      0 < errorAverageConstant h oracle params / confidence :=
    div_pos herrorPos confidence_pos
  have hexitSubset :
      {omega | exitTime run X omega ≤ K} ⊆
        {omega | ENNReal.ofReal
            (errorAverageConstant h oracle params / confidence) ≤
          activeGradientErrorEnergy run X K omega} := by
    intro omega homega
    exact exit_imp_activeGradientErrorEnergy_ge K hK confidence X initial_mem
      run h_region omega homega
  have hmarkov := measure_activeGradientErrorEnergy_ge_le run X hX initial_mem
    confidence h_region K (errorAverageConstant h oracle params / confidence) hthresholdPos
  have hstopped :=
    (scheduledStoppedEnergyBounds K hK confidence X hX initial_mem run h_region).1
  have hquotient :
      stoppedGradientErrorEnergy run X K /
          (errorAverageConstant h oracle params / confidence) ≤
        errorAverageConstant h oracle params /
          (errorAverageConstant h oracle params / confidence) :=
    (div_le_div_iff_of_pos_right hthresholdPos).2 hstopped
  have hcancel :
      errorAverageConstant h oracle params /
          (errorAverageConstant h oracle params / confidence) = confidence := by
    field_simp [herrorPos.ne', confidence_pos.ne']
  calc
    ℙ {omega | exitTime run X omega ≤ K} ≤
        ℙ {omega | ENNReal.ofReal
            (errorAverageConstant h oracle params / confidence) ≤
          activeGradientErrorEnergy run X K omega} := measure_mono hexitSubset
    _ ≤ ENNReal.ofReal
        (stoppedGradientErrorEnergy run X K /
          (errorAverageConstant h oracle params / confidence)) := hmarkov
    _ ≤ ENNReal.ofReal
        (errorAverageConstant h oracle params /
          (errorAverageConstant h oracle params / confidence)) :=
      ENNReal.ofReal_le_ofReal hquotient
    _ = ENNReal.ofReal confidence := by rw [hcancel]

/-- Every corrected scheduled attempt survives its
localization test with probability at least `1 - confidence`. -/
theorem survivalProbability_ge
    (K : ℕ) (hK : 2 ≤ K) (confidence : ℝ)
    (confidence_pos : 0 < confidence)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (run : ScheduledRun h oracle ℙ x₀ multiplier₀ params K)
    (h_region : RegionCondition h oracle params confidence X) :
    ENNReal.ofReal (1 - confidence) ≤ ℙ (survivalEvent run X K) := by
  let exitEvent : Set Ω := {omega | exitTime run X omega ≤ K}
  have hexitEvent :
      exitEvent = ⋃ j ∈ Finset.Icc 1 K, run.point j ⁻¹' Xᶜ := by
    ext omega
    simp only [exitEvent, Set.mem_setOf_eq, exitTime_le_iff]
    simp
  have hexitNullMeasurable : NullMeasurableSet exitEvent ℙ := by
    rw [hexitEvent]
    exact (Finset.Icc 1 K).nullMeasurableSet_biUnion fun j _hj ↦
      (run.aemeasurable_point j).nullMeasurableSet_preimage hX.compl
  have hsurvival : survivalEvent run X K = exitEventᶜ := by
    ext omega
    rw [mem_survivalEvent]
    simp only [Set.mem_compl_iff, exitEvent, Set.mem_setOf_eq, exitTime_le_iff]
    simp
  have hexit : ℙ exitEvent ≤ ENNReal.ofReal confidence :=
    exitProbability_le K hK confidence confidence_pos X hX initial_mem run h_region
  -- Convert the exit upper bound through probability complementation.
  rw [hsurvival, prob_compl_eq_one_sub₀ hexitNullMeasurable,
    ENNReal.ofReal_sub 1 confidence_pos.le, ENNReal.ofReal_one]
  exact tsub_le_tsub_left hexit 1

end Localization

end StochasticRun

end LALM.Correction

end

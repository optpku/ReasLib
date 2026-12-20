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

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedPath
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedEstimatorRecursion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy bounds for the stopped SPIDER schedule

The rounded inner batch size makes the coupling between the SPIDER
estimator-error recursion and the base-step Lyapunov bound small enough to
bound both expected energies. For horizons of at least two, these bounds depend
on the oracle noise level and the prescribed base Lyapunov constants. With an
exit threshold equal to the error allowance divided by the failure tolerance,
the probability of surviving the horizon is at least one minus that tolerance.
-/

public section

open MeasureTheory
open scoped NNReal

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
variable {confidence : ℝ} {K : ℕ}
variable {X : Set (EuclideanSpace ℝ (Fin n))}

/-- The base stochastic error-step coefficient is strictly positive for any valid parameters. -/
lemma errorStepConstant_pos
    (h : EqualityConstrained.Regularity f c)
    (params : LALM.Parameters h x₀ multiplier₀) :
    0 < LALM.Base.errorStepConstant h params := by
  have hbeta : 0 < (params.beta : ℝ) := params.spec.1.2.1
  have hrho : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  have hfirst : 0 < (2 : ℝ) / params.beta := by positivity
  have hsecond : 0 ≤ LALM.multiplierErrorConstant h / params.rho := by
    rw [LALM.multiplierErrorConstant_def]
    positivity
  have hlyapunov : 0 < LALM.Base.lyapunovErrorConstant h params := by
    rw [LALM.Base.lyapunovErrorConstant_def]
    exact add_pos_of_pos_of_nonneg hfirst hsecond
  rw [LALM.Base.errorStepConstant_def]
  positivity

/-- For every horizon, the base SPIDER schedule rounds the inner batch up so that
the product of the base error-step weight and the moment recursion coefficient is at most one half. -/
lemma baseScheduleErrorStepCoefficient_le_half
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀) (K : ℕ) :
    LALM.Base.errorStepConstant h params *
        ((SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2 /
          (SPIDER.roundedInnerBatchSize (LALM.Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℝ)) ≤
      (1 : ℝ) / 2 := by
  let b := SPIDER.roundedInnerBatchSize (LALM.Base.errorStepConstant h params)
    oracle.meanSquareLipschitz (SPIDER.refreshPeriod K)
  have hbatch :=
    (SPIDER.sufficientInnerBatchSize_iff (LALM.Base.errorStepConstant h params)
      oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) b).mp
      (SPIDER.roundedInnerBatchSize_isSufficient (LALM.Base.errorStepConstant h params)
        oracle.meanSquareLipschitz (SPIDER.refreshPeriod K))
  have hb : 0 < (b : ℝ) := by positivity
  change LALM.Base.errorStepConstant h params *
    ((SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2 / (b : ℝ)) ≤ (1 : ℝ) / 2
  have hdivided :
      (2 * LALM.Base.errorStepConstant h params *
        (SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2) / (b : ℝ) ≤ 1 :=
    (div_le_iff₀ hb).2 (by simpa only [one_mul] using hbatch)
  calc
    LALM.Base.errorStepConstant h params *
        ((SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2 / (b : ℝ)) =
        ((2 * LALM.Base.errorStepConstant h params *
          (SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2) / (b : ℝ)) / 2 := by
      ring
    _ ≤ (1 : ℝ) / 2 := div_le_div_of_nonneg_right hdivided (by norm_num)

/-- At a base SPIDER horizon of at least two, the finite stopped path and actual
stopped moment recursion give bounds on the total clipped estimator-error and base-step
energies by the stochastic allowances, provided the path budget and error coefficient
are the prescribed base constants. -/
theorem finiteStoppedScheduledEnergyBounds
    (attempt : SPIDER.StoppedScheduledAttempt h oracle P x₀ multiplier₀
      params confidence K X)
    (hK : 2 ≤ K)
    (path : FiniteStoppedPath attempt)
    (recursion : FiniteStoppedSPIDERRecursion attempt)
    (hbudget : path.baseStepBudget =
      LALM.Base.initialStepBound h params)
    (hcoefficient : path.errorStepCoefficient =
      LALM.Base.errorStepConstant h params) :
    stoppedGradientErrorEnergy attempt ≤
        LALM.StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params) ∧
      stoppedBaseStepEnergy attempt ≤
        LALM.StochasticComplexity.stepAverageConstant oracle.noiseLevel
          (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params) := by
  let coefficient : ℝ :=
    (SPIDER.refreshPeriod K : ℝ) * (oracle.meanSquareLipschitz : ℝ) ^ 2 /
      (SPIDER.roundedInnerBatchSize (LALM.Base.errorStepConstant h params)
        oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℝ)
  have hsteps :
      stoppedBaseStepEnergy attempt ≤
        LALM.Base.initialStepBound h params +
          LALM.Base.errorStepConstant h params *
            stoppedGradientErrorEnergy attempt := by
    simpa only [hbudget, hcoefficient] using path.baseStepEnergy_le
  have herrors :
      stoppedGradientErrorEnergy attempt ≤
        (K : ℝ) * (oracle.noiseLevel : ℝ) ^ 2 / ((SPIDER.refreshBatchSize K : ℕ) : ℝ) +
          coefficient * stoppedBaseStepEnergy attempt :=
    stoppedGradientErrorEnergy_le attempt recursion
  rw [SPIDER.refreshBatchSize_coe K hK] at herrors
  have hKreal : 0 < (K : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hK)
  have hKzero : (K : ℝ) ≠ 0 := hKreal.ne'
  have hvariance :
      (K : ℝ) * (oracle.noiseLevel : ℝ) ^ 2 / K =
        (oracle.noiseLevel : ℝ) ^ 2 := by
    field_simp [hKzero] <;> ring
  rw [hvariance] at herrors
  have hDpos : 0 < LALM.Base.errorStepConstant h params :=
    errorStepConstant_pos h params
  have hDzero : LALM.Base.errorStepConstant h params ≠ 0 :=
    hDpos.ne'
  have hD0nonneg :
      0 ≤ LALM.Base.initialStepBound h params := by
    rw [← hbudget]
    exact path.baseStepBudget_nonneg
  have herrorNonneg : 0 ≤ stoppedGradientErrorEnergy attempt := by
    unfold stoppedGradientErrorEnergy
    apply Finset.sum_nonneg
    intro k hk
    unfold activeGradientErrorMeanSquare
    exact integral_nonneg (fun omega ↦
      activeGradientErrorIntegrand_nonneg attempt k omega)
  have hcoefficientNonneg : 0 ≤ coefficient := by
    dsimp only [coefficient]
    positivity
  have hcombined :
      stoppedGradientErrorEnergy attempt ≤
        (oracle.noiseLevel : ℝ) ^ 2 +
          coefficient * (LALM.Base.initialStepBound h params +
            LALM.Base.errorStepConstant h params * stoppedGradientErrorEnergy attempt) :=
    herrors.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsteps hcoefficientNonneg))
  have habsorb := baseScheduleErrorStepCoefficient_le_half h oracle params K
  have habsorbCommuted :
      coefficient * LALM.Base.errorStepConstant h params ≤ (1 : ℝ) / 2 := by
    change LALM.Base.errorStepConstant h params * coefficient ≤ (1 : ℝ) / 2 at habsorb
    rwa [mul_comm] at habsorb
  have habsorbError :=
    mul_le_mul_of_nonneg_right habsorbCommuted herrorNonneg
  have hcoefficientLe :
      coefficient ≤ ((1 : ℝ) / 2) / LALM.Base.errorStepConstant h params :=
    (le_div_iff₀ hDpos).2 habsorbCommuted
  have hinitialNormalized :
      coefficient * LALM.Base.initialStepBound h params ≤
        LALM.Base.initialStepBound h params / (2 * LALM.Base.errorStepConstant h params) := by
    calc
      coefficient * LALM.Base.initialStepBound h params ≤
          ((1 : ℝ) / 2) / LALM.Base.errorStepConstant h params *
            LALM.Base.initialStepBound h params :=
        mul_le_mul_of_nonneg_right hcoefficientLe hD0nonneg
      _ = LALM.Base.initialStepBound h params / (2 * LALM.Base.errorStepConstant h params) := by
        field_simp [hDzero] <;> ring
  have hbound :
      stoppedGradientErrorEnergy attempt ≤
        (oracle.noiseLevel : ℝ) ^ 2 + LALM.Base.initialStepBound h params /
          (2 * LALM.Base.errorStepConstant h params) +
          (1 / 2 : ℝ) * stoppedGradientErrorEnergy attempt := by
    calc
      stoppedGradientErrorEnergy attempt ≤
          (oracle.noiseLevel : ℝ) ^ 2 +
            coefficient * (LALM.Base.initialStepBound h params +
              LALM.Base.errorStepConstant h params * stoppedGradientErrorEnergy attempt) :=
        hcombined
      _ = (oracle.noiseLevel : ℝ) ^ 2 + coefficient * LALM.Base.initialStepBound h params +
          (coefficient * LALM.Base.errorStepConstant h params) *
            stoppedGradientErrorEnergy attempt := by ring
      _ ≤ (oracle.noiseLevel : ℝ) ^ 2 + LALM.Base.initialStepBound h params /
          (2 * LALM.Base.errorStepConstant h params) +
          (1 / 2 : ℝ) * stoppedGradientErrorEnergy attempt :=
        add_le_add (add_le_add le_rfl hinitialNormalized) habsorbError
  have hinitialDouble :
      2 * (LALM.Base.initialStepBound h params /
        (2 * LALM.Base.errorStepConstant h params)) =
        LALM.Base.initialStepBound h params /
          LALM.Base.errorStepConstant h params := by
    field_simp [hDzero] <;> ring
  have herrorBound :
      stoppedGradientErrorEnergy attempt ≤
        LALM.StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params) := by
    rw [LALM.StochasticComplexity.errorAverageConstant_def]
    linarith [hbound, hinitialDouble]
  have hstepBound :
      stoppedBaseStepEnergy attempt ≤
        LALM.StochasticComplexity.stepAverageConstant oracle.noiseLevel
          (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params) := by
    calc
      stoppedBaseStepEnergy attempt ≤
          LALM.Base.initialStepBound h params +
            LALM.Base.errorStepConstant h params *
              stoppedGradientErrorEnergy attempt := hsteps
      _ ≤ LALM.Base.initialStepBound h params +
          LALM.Base.errorStepConstant h params *
            LALM.StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params) :=
        add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_left herrorBound hDpos.le)
      _ = LALM.StochasticComplexity.stepAverageConstant oracle.noiseLevel
          (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params) := by
        rw [LALM.StochasticComplexity.errorAverageConstant_def,
          LALM.StochasticComplexity.stepAverageConstant_def]
        field_simp [hDzero] <;> ring
  exact ⟨herrorBound, hstepBound⟩

/-- For the finite stopped SPIDER schedule with horizon at least two, the actual
stopped conditional moment recursion and the prescribed path budget and error
coefficient bound the error energy. If the pathwise exit threshold is the
scheduled error allowance divided by positive `confidence`, the probability of
surviving the horizon is at least `ENNReal.ofReal (1 - confidence)`. -/
theorem finiteStoppedScheduledSuccessProbability
    (attempt : SPIDER.StoppedScheduledAttempt h oracle P x₀ multiplier₀
      params confidence K X)
    (hK : 2 ≤ K) (confidence_pos : 0 < confidence)
    (path : FiniteStoppedPath attempt)
    (recursion : FiniteStoppedSPIDERRecursion attempt)
    (budget_eq : path.baseStepBudget =
      LALM.Base.initialStepBound h params)
    (coefficient_eq : path.errorStepCoefficient =
      LALM.Base.errorStepConstant h params)
    (control : FiniteStoppedExitControl path)
    (threshold_eq : control.threshold =
      LALM.StochasticComplexity.errorAverageConstant oracle.noiseLevel
        (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params) / confidence) :
    ENNReal.ofReal (1 - confidence) ≤ P (attempt.successEvent) := by
  have henergy :=
    (finiteStoppedScheduledEnergyBounds attempt hK path recursion
      budget_eq coefficient_eq).1
  exact control.successProbability_lower path
    (LALM.StochasticComplexity.errorAverageConstant oracle.noiseLevel
      (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params))
    confidence_pos threshold_eq henergy

end LALM.FiniteStopped.StoppedAttemptAnalysis

end

module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.CanonicalAttempt
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedPath
import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedEstimatorBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy and success bounds for a stopped SPIDER schedule

For a corrected SPIDER schedule with horizon at least two, the finite stopped
path bounds the cumulative base-step energy in terms of estimator-error
energy. The prescribed batch sizes make the feedback coefficient at most one
half, giving horizon-independent bounds on both energies.

When the exit threshold is the estimator-error bound divided by a positive
confidence parameter, the probability of success is at least one minus that
parameter.
-/

public section

open MeasureTheory
open scoped NNReal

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

variable {confidence : ℝ} {K : ℕ}
variable {X : Set (EuclideanSpace ℝ (Fin n))}

/-- For a corrected SPIDER schedule with horizon at least two, a finite stopped path
with base-step budget `initialStepBound` and error coefficient `errorStepConstant`
bounds the stopped estimator-error and base-step energies by `errorAverageConstant`
and `stepAverageConstant`, respectively. -/
theorem scheduledEnergyBounds
    (attempt : SPIDER.Correction.StoppedScheduledAttempt h oracle P x₀ multiplier₀
      params confidence K X)
    (hK : 2 ≤ K)
    (path : FiniteStoppedPath attempt)
    (hbudget : path.baseStepBudget = initialStepBound h params)
    (hcoefficient : path.errorStepCoefficient = errorStepConstant h params) :
    stoppedGradientErrorEnergy attempt ≤ errorAverageConstant h oracle params ∧
      stoppedBaseStepEnergy attempt ≤ stepAverageConstant h oracle params := by
  let coefficient : ℝ :=
    (SPIDER.refreshPeriod K : ℝ) * (oracle.meanSquareLipschitz : ℝ) ^ 2 *
      displacementFactor h params.delta ^ 2 /
        (SPIDER.Correction.innerBatchSize h oracle params K : ℝ)
  have hKreal : 0 < (K : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hK)
  have hvariance :
      (K : ℝ) * (oracle.noiseLevel : ℝ) ^ 2 / K = (oracle.noiseLevel : ℝ) ^ 2 := by
    field_simp [hKreal.ne']
  have herrors :
      stoppedGradientErrorEnergy attempt ≤
        (K : ℝ) * (oracle.noiseLevel : ℝ) ^ 2 /
          ((SPIDER.refreshBatchSize K : ℕ) : ℝ) +
          coefficient * stoppedBaseStepEnergy attempt :=
    stoppedGradientErrorEnergy_le_scaledBaseStep attempt
  rw [SPIDER.refreshBatchSize_coe K hK, hvariance] at herrors
  let coupling : FiniteStoppedEnergyCouplingData path :=
    { errorBudget := (oracle.noiseLevel : ℝ) ^ 2
      errorBaseCoefficient := coefficient
      errorBudget_nonneg := sq_nonneg _
      errorBaseCoefficient_nonneg := by
        dsimp only [coefficient]
        positivity
      errorEnergy_le := herrors }
  have hcontract : path.errorStepCoefficient * coupling.errorBaseCoefficient ≤ (1 : ℝ) / 2 := by
    rw [hcoefficient]
    exact SPIDER.Correction.scheduledErrorStepCoefficient_le_half h oracle params K
  have habsorb := FiniteStoppedEnergyCouplingData.errorEnergy_le_of_half path coupling hcontract
  change stoppedGradientErrorEnergy attempt ≤
    2 * ((oracle.noiseLevel : ℝ) ^ 2 + coefficient * path.baseStepBudget) at habsorb
  rw [hbudget] at habsorb
  have hDpos := errorStepConstant_pos h params
  have hD0nonneg : 0 ≤ initialStepBound h params := hbudget ▸ path.baseStepBudget_nonneg
  have hcoefficientLe : coefficient ≤ ((1 : ℝ) / 2) / errorStepConstant h params := by
    apply (le_div_iff₀ hDpos).2
    simpa only [hcoefficient, mul_comm] using hcontract
  have herrorBound :
      stoppedGradientErrorEnergy attempt ≤ errorAverageConstant h oracle params := by
    calc
      stoppedGradientErrorEnergy attempt ≤
          2 * ((oracle.noiseLevel : ℝ) ^ 2 + coefficient * initialStepBound h params) :=
        habsorb
      _ ≤ 2 * ((oracle.noiseLevel : ℝ) ^ 2 +
          (((1 : ℝ) / 2) / errorStepConstant h params) * initialStepBound h params) :=
        mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoefficientLe hD0nonneg)) (by norm_num)
      _ = errorAverageConstant h oracle params := by
        rw [errorAverageConstant_def]
        field_simp [hDpos.ne']
  have hstepBound : stoppedBaseStepEnergy attempt ≤ stepAverageConstant h oracle params := by
    calc
      stoppedBaseStepEnergy attempt ≤
          initialStepBound h params + errorStepConstant h params *
            stoppedGradientErrorEnergy attempt := by
        simpa only [hbudget, hcoefficient] using path.baseStepEnergy_le
      _ ≤ initialStepBound h params +
          errorStepConstant h params * errorAverageConstant h oracle params :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left herrorBound hDpos.le)
      _ = stepAverageConstant h oracle params := by
        rw [errorAverageConstant_def, stepAverageConstant_def]
        field_simp [hDpos.ne']
        ring
  exact ⟨herrorBound, hstepBound⟩

/-- For a corrected SPIDER attempt with horizon at least two, the prescribed initial
step budget and error coefficient bound the stopped estimator-error energy by
`errorAverageConstant`. With exit threshold `errorAverageConstant h oracle params / confidence`
and positive `confidence`, the success probability is at least
`ENNReal.ofReal (1 - confidence)`. -/
theorem scheduledSuccessProbability
    (attempt : SPIDER.Correction.StoppedScheduledAttempt h oracle P x₀ multiplier₀
      params confidence K X)
    (hK : 2 ≤ K) (confidence_pos : 0 < confidence)
    (path : FiniteStoppedPath attempt)
    (budget_eq : path.baseStepBudget = initialStepBound h params)
    (coefficient_eq : path.errorStepCoefficient = errorStepConstant h params)
    (control : FiniteStoppedExitControl attempt)
    (threshold_eq : control.threshold =
      errorAverageConstant h oracle params / confidence) :
    ENNReal.ofReal (1 - confidence) ≤ P (successEvent attempt) := by
  have henergy :=
    (scheduledEnergyBounds attempt hK path budget_eq coefficient_eq).1
  exact control.successProbability_lower
    (errorAverageConstant h oracle params) confidence_pos threshold_eq henergy

end StoppedAttemptAnalysis

end LALM.Correction

end

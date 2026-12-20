/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.SPIDER.Schedule
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionStochasticConstants
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionStochasticRun
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SPIDER scheduling for stochastic correction runs

The inner batch size rounds up twice the error-step coefficient times the refresh
period, the squared mean-square Lipschitz coefficient, and the squared corrected
displacement factor, with a minimum of one. This choice makes the scheduled
error-step coefficient at most one half. A scheduled run uses this inner batch
size together with the horizon-dependent SPIDER refresh period and refresh batch
size.
-/

public section

open MeasureTheory
open scoped NNReal

namespace SPIDER.Correction

universe u v

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}

/-- The corrected SPIDER inner batch size rounds up the product of twice the error-step
coefficient, the squared mean-square Lipschitz coefficient `Lₛ²`, the squared corrected
displacement factor `(χᶜᵒʳ)²`, and the refresh period, with a minimum size of one. -/
@[expose] noncomputable def innerBatchSize
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Correction.Parameters h x₀ multiplier₀) (K : ℕ) : ℕ+ :=
  (max 1 (Nat.ceil
    (2 * LALM.Correction.errorStepConstant h params *
      oracle.meanSquareLipschitz ^ 2 *
      LALM.Correction.displacementFactor h params.delta ^ 2 *
      SPIDER.refreshPeriod K))).toPNat'

/-- The corrected inner batch size exposes the exact displacement-factor scaling. -/
theorem innerBatchSize_coe
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Correction.Parameters h x₀ multiplier₀) (K : ℕ) :
    (innerBatchSize h oracle params K : ℕ) =
      max 1 (Nat.ceil
        (2 * LALM.Correction.errorStepConstant h params *
          oracle.meanSquareLipschitz ^ 2 *
          LALM.Correction.displacementFactor h params.delta ^ 2 *
          SPIDER.refreshPeriod K)) := by
  -- The defining maximum is positive, so `toPNat'` preserves it on coercion.
  have hmaxPos :
      0 < max 1 (Nat.ceil
        (2 * LALM.Correction.errorStepConstant h params *
          oracle.meanSquareLipschitz ^ 2 *
          LALM.Correction.displacementFactor h params.delta ^ 2 *
          SPIDER.refreshPeriod K)) :=
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  rw [innerBatchSize, Nat.toPNat'_coe, ite_eq_left hmaxPos]

/-- Dividing the corrected SPIDER error-step weight by the prescribed inner batch size
gives at most one half. The weight includes the refresh period, the squared mean-square
Lipschitz coefficient, and the squared corrected displacement factor. -/
theorem scheduledErrorStepCoefficient_le_half
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Correction.Parameters h x₀ multiplier₀) (K : ℕ) :
    LALM.Correction.errorStepConstant h params *
        ((SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2 *
          LALM.Correction.displacementFactor h params.delta ^ 2 /
            (innerBatchSize h oracle params K : ℝ)) ≤
      (1 : ℝ) / 2 := by
  -- The defining ceiling puts the full corrected threshold below the batch size.
  have hbatch :
      2 * LALM.Correction.errorStepConstant h params *
          oracle.meanSquareLipschitz ^ 2 *
            LALM.Correction.displacementFactor h params.delta ^ 2 *
              (SPIDER.refreshPeriod K : ℝ) ≤
        (innerBatchSize h oracle params K : ℝ) := by
    change _ ≤ ((innerBatchSize h oracle params K : ℕ) : ℝ)
    rw [innerBatchSize_coe]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hb : 0 < (innerBatchSize h oracle params K : ℝ) := by positivity
  have hdivided :
      (2 * LALM.Correction.errorStepConstant h params *
          oracle.meanSquareLipschitz ^ 2 *
            LALM.Correction.displacementFactor h params.delta ^ 2 *
              (SPIDER.refreshPeriod K : ℝ)) /
          (innerBatchSize h oracle params K : ℝ) ≤ 1 := by
    calc
      (2 * LALM.Correction.errorStepConstant h params *
          oracle.meanSquareLipschitz ^ 2 *
            LALM.Correction.displacementFactor h params.delta ^ 2 *
              (SPIDER.refreshPeriod K : ℝ)) /
          (innerBatchSize h oracle params K : ℝ) ≤
          (innerBatchSize h oracle params K : ℝ) /
            (innerBatchSize h oracle params K : ℝ) :=
        (div_le_div_iff_of_pos_right hb).2 hbatch
      _ = 1 := div_self hb.ne'
  -- Rearrange the threshold quotient into the recursion coefficient.
  calc
    LALM.Correction.errorStepConstant h params *
        ((SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2 *
          LALM.Correction.displacementFactor h params.delta ^ 2 /
            (innerBatchSize h oracle params K : ℝ)) =
        ((2 * LALM.Correction.errorStepConstant h params *
            oracle.meanSquareLipschitz ^ 2 *
              LALM.Correction.displacementFactor h params.delta ^ 2 *
                (SPIDER.refreshPeriod K : ℝ)) /
            (innerBatchSize h oracle params K : ℝ)) / 2 := by
      ring
    _ ≤ (1 : ℝ) / 2 :=
      div_le_div_of_nonneg_right hdivided (by norm_num)

/-- A stochastic NR-LALM+SOC run using the prescribed horizon-dependent
SPIDER refresh period and batch sizes. -/
abbrev ScheduledRun
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (x₀ : EuclideanSpace ℝ (Fin n))
    (multiplier₀ : EuclideanSpace ℝ (Fin m))
    (params : LALM.Correction.Parameters h x₀ multiplier₀) (K : ℕ) :=
  LALM.Correction.StochasticRun h oracle P x₀ multiplier₀ params
    (SPIDER.refreshPeriod K) (SPIDER.refreshBatchSize K) (innerBatchSize h oracle params K)

end SPIDER.Correction

end

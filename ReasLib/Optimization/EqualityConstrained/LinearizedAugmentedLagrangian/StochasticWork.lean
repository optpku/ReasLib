/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticComplexity
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticSchedule
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticTrace
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticLyapunov
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.ComparisonConstants
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Work bounds for the stochastic linearized augmented Lagrangian method

The stochastic-gradient count charges one evaluation per sample at a SPIDER
refresh and two per sample at an incremental update. Counting refreshes and
bounding the rounded inner batch size gives a finite-horizon bound.

With the canonical iteration budget, the gradient count is `O(ε⁻³)` as the
positive tolerance tends to zero. Constraint evaluations, constraint Jacobian
evaluations, and Jacobian-induced linear solves each have count `O(ε⁻²)`.
-/

public section

open MeasureTheory
open scoped BigOperators NNReal

namespace LALM.StochasticRun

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
variable {params : LALM.Parameters h x₀ multiplier₀}

/-- Among the first `K` indices, at most `q` are
divisible by `q` whenever `K ≤ q ^ 2`. -/
private lemma refreshIndexCard_le
    (K q : ℕ) (hq : 0 < q) (hKq : K ≤ q * q) :
    ((Finset.range K).filter (fun k ↦ k % q = 0)).card ≤ q := by
  have hcard :
      ((Finset.range K).filter (fun k ↦ k % q = 0)).card ≤
        (Finset.range q).card := by
    apply Finset.card_le_card_of_injOn (fun k ↦ k / q)
    · intro k hk
      have hk' := Finset.mem_filter.mp hk
      apply Finset.mem_range.mpr
      rw [Nat.div_lt_iff_lt_mul hq]
      exact lt_of_lt_of_le (Finset.mem_range.mp hk'.1) hKq
    · intro x hx y hy hxy
      change x / q = y / q at hxy
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      have hxmod : x % q = 0 := hx'.2
      have hymod : y % q = 0 := hy'.2
      have hxrepr := Nat.div_add_mod x q
      have hyrepr := Nat.div_add_mod y q
      calc
        x = q * (x / q) + x % q := hxrepr.symm
        _ = q * (x / q) := by rw [hxmod, Nat.add_zero]
        _ = q * (y / q) := by rw [hxy]
        _ = q * (y / q) + y % q := by rw [hymod, Nat.add_zero]
        _ = y := hyrepr
  simpa only [Finset.card_range] using hcard

/-- The scheduled refresh period squared covers the
full iteration horizon. -/
private lemma iteration_le_refreshPeriod_sq (K : ℕ) (hK : 2 ≤ K) :
    K ≤ (SPIDER.refreshPeriod K : ℕ) * (SPIDER.refreshPeriod K : ℕ) := by
  have hsqrtNonneg := Real.sqrt_nonneg (K : ℝ)
  have hsqrtSquare := Real.sq_sqrt (Nat.cast_nonneg K)
  have hsqrtCeil := Nat.le_ceil (Real.sqrt K)
  have hceilNonneg :
      (0 : ℝ) ≤ (Nat.ceil (Real.sqrt K) : ℝ) := Nat.cast_nonneg _
  have hreal :
      (K : ℝ) ≤ (Nat.ceil (Real.sqrt K) : ℝ) * Nat.ceil (Real.sqrt K) := by
    nlinarith
  rw [SPIDER.refreshPeriod_coe K hK]
  exact_mod_cast hreal

/-- The scheduled refresh period is at most one plus
the square root of the iteration horizon. -/
private lemma refreshPeriod_le_sqrt_add_one (K : ℕ) (hK : 2 ≤ K) :
    ((SPIDER.refreshPeriod K : ℕ) : ℝ) ≤ Real.sqrt K + 1 := by
  rw [SPIDER.refreshPeriod_coe K hK]
  exact (Nat.ceil_lt_add_one (Real.sqrt_nonneg (K : ℝ))).le

/-- The stochastic error-step coefficient is strictly
positive. -/
private lemma errorStepConstant_pos
    (h : EqualityConstrained.Regularity f c)
    (params : LALM.Parameters h x₀ multiplier₀) :
    0 < LALM.Base.errorStepConstant h params := by
  have hbeta : 0 < (params.beta : ℝ) := params.spec.1.2.1
  have hrho : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  have hfirst : 0 < (2 : ℝ) / params.beta := by positivity
  have hsecond :
      0 ≤ ((4 : ℝ) / h.licqModulus ^ 2) / params.rho := by positivity
  have hsum :
      0 < (2 : ℝ) / params.beta +
        ((4 : ℝ) / h.licqModulus ^ 2) / params.rho :=
    add_pos_of_pos_of_nonneg hfirst hsecond
  rw [LALM.Base.errorStepConstant_def, LALM.Base.lyapunovErrorConstant_def,
    LALM.multiplierErrorConstant_def]
  positivity

/-- The scheduled inner batch is bounded by its
real-valued linear expression in the refresh period. -/
private lemma innerBatchSize_le_linear
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀) (K : ℕ) :
    ((SPIDER.roundedInnerBatchSize
        (LALM.Base.errorStepConstant h params) oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℕ) : ℝ) ≤
      2 * LALM.Base.errorStepConstant h params * oracle.meanSquareLipschitz ^ 2 *
        (SPIDER.refreshPeriod K : ℕ) + 1 := by
  let A : ℝ :=
    2 * LALM.Base.errorStepConstant h params * oracle.meanSquareLipschitz ^ 2
  have hA : 0 ≤ A := by
    dsimp only [A]
    positivity [errorStepConstant_pos h params]
  have hargument :
      0 ≤ A * (SPIDER.refreshPeriod K : ℕ) :=
    mul_nonneg hA (Nat.cast_nonneg _)
  have hceiling := Nat.ceil_lt_add_one hargument
  have honeLe :
      (1 : ℝ) ≤ A * (SPIDER.refreshPeriod K : ℕ) + 1 := by
    linarith
  rw [SPIDER.roundedInnerBatchSize_coe, Nat.cast_max]
  apply max_le
  · simpa only [A, Nat.cast_one] using honeLe
  · dsimp only [A] at hceiling ⊢
    exact hceiling.le

/-- For a SPIDER-scheduled trajectory with horizon `K ≥ 2`, total stochastic-gradient
work is bounded by the refresh period times `K` plus twice the inner batch size times `K`. -/
theorem Trajectory.gradientEvaluationCount_le_schedule
    {Param : Type*} (coeff : PositivePenaltyParameters Param)
    (parameters : Param) (errorStepWeight : ℝ)
    (K : ℕ) (hK : 2 ≤ K)
    (run : ScheduledTrajectory h oracle ℙ x₀ multiplier₀ coeff parameters errorStepWeight K) :
    run.gradientEvaluationCount K ≤
      (SPIDER.refreshPeriod K : ℕ) * K +
        2 * K * (SPIDER.roundedInnerBatchSize errorStepWeight oracle.meanSquareLipschitz
          (SPIDER.refreshPeriod K) : ℕ) := by
  let innerBatch := SPIDER.roundedInnerBatchSize errorStepWeight oracle.meanSquareLipschitz
    (SPIDER.refreshPeriod K)
  have hq : 0 < (SPIDER.refreshPeriod K : ℕ) :=
    (SPIDER.refreshPeriod K).pos
  have hrefreshCard := refreshIndexCard_le K (SPIDER.refreshPeriod K)
    hq (iteration_le_refreshPeriod_sq K hK)
  calc
    run.gradientEvaluationCount K =
        ∑ k ∈ Finset.range K,
          if k % (SPIDER.refreshPeriod K : ℕ) = 0 then
            (SPIDER.refreshBatchSize K : ℕ)
          else 2 * (innerBatch : ℕ) :=
      run.gradientEvaluationCount_spec K
    _ ≤ ∑ k ∈ Finset.range K,
        ((if k % (SPIDER.refreshPeriod K : ℕ) = 0 then
            (SPIDER.refreshBatchSize K : ℕ) else 0) +
          2 * (innerBatch : ℕ)) := by
      apply Finset.sum_le_sum
      intro k hk
      split
      · omega
      · omega
    _ = ((Finset.range K).filter
          (fun k ↦ k % (SPIDER.refreshPeriod K : ℕ) = 0)).card *
          (SPIDER.refreshBatchSize K : ℕ) +
        K * (2 * (innerBatch : ℕ)) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_id]
    _ ≤ (SPIDER.refreshPeriod K : ℕ) * K +
        K * (2 * (innerBatch : ℕ)) := by
      rw [SPIDER.refreshBatchSize_coe K hK]
      exact add_le_add (Nat.mul_le_mul_right K hrefreshCard) le_rfl
    _ = (SPIDER.refreshPeriod K : ℕ) * K +
        2 * K * (innerBatch : ℕ) := by ring

/-- With the prescribed SPIDER schedule and canonical
`O(ε⁻²)` iteration budget, the stochastic-gradient evaluation count is
`O(ε⁻³)` as `ε → 0⁺`. -/
theorem gradientEvaluationCount_isBigO
    (run : ∀ ε : ℝ≥0, ScheduledTrajectory h oracle ℙ x₀ multiplier₀
      LALM.Parameters.positivePenaltyParameters params (LALM.Base.errorStepConstant h params)
      (StochasticComplexity.iterationBudget (StochasticComplexity.complexityConstant
        (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound) oracle.noiseLevel
        (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params)) ε)) :
    (fun ε : ℝ≥0 ↦
      (Trajectory.gradientEvaluationCount (run ε)
        (StochasticComplexity.iterationBudget
          (StochasticComplexity.complexityConstant
            (LALM.stochasticResidualConstant h params.delta params.beta params.rho
              params.multiplierBound) oracle.noiseLevel
            (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params)) ε) : ℝ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 3 := by
  let C : ℝ := StochasticComplexity.complexityConstant
    (LALM.stochasticResidualConstant h params.delta params.beta params.rho
      params.multiplierBound) oracle.noiseLevel
    (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params)
  let D : ℝ := |C| + 3
  let A : ℝ :=
    2 * LALM.Base.errorStepConstant h params * oracle.meanSquareLipschitz ^ 2
  let M : ℝ := D * ((D + 1) + 2 * (A * (D + 1) + 1))
  refine Asymptotics.IsBigO.of_bound M ?_
  have hzeroLtOne : (0 : ℝ≥0) < 1 := by norm_num
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hzeroLtOne)] with ε hεpos hεone
  let x : ℝ := (ε : ℝ)⁻¹
  let K : ℕ := StochasticComplexity.iterationBudget C ε
  let innerBatch := SPIDER.roundedInnerBatchSize (LALM.Base.errorStepConstant h params)
    oracle.meanSquareLipschitz (SPIDER.refreshPeriod K)
  have hεreal : 0 < (ε : ℝ) := by
    exact_mod_cast hεpos
  have hεrealOne : (ε : ℝ) ≤ 1 := by
    exact_mod_cast hεone.le
  have hx : 1 ≤ x := by
    dsimp only [x]
    exact (one_le_inv₀ hεreal).2 hεrealOne
  have hxNonneg : 0 ≤ x := le_trans zero_le_one hx
  have hxSq : 1 ≤ x ^ 2 := by nlinarith
  have hxSqNonneg : 0 ≤ x ^ 2 := sq_nonneg x
  have hD : 1 ≤ D := by
    dsimp only [D]
    linarith [abs_nonneg C]
  have hDNonneg : 0 ≤ D := le_trans zero_le_one hD
  have hA : 0 ≤ A := by
    dsimp only [A]
    positivity [errorStepConstant_pos h params]
  have hK : 2 ≤ K := by
    dsimp only [K]
    exact (StochasticComplexity.iterationBudget_spec C ε).1
  have hKNonneg : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
  have hzeroOne : (0 : ℝ) ≤ 1 := by norm_num
  have hKBound : (K : ℝ) ≤ D * x ^ 2 := by
    dsimp only [K]
    rw [StochasticComplexity.iterationBudget_def]
    by_cases hC : 0 ≤ C
    · have hargument : 0 ≤ C * x ^ 2 := mul_nonneg hC hxSqNonneg
      have hceiling := Nat.ceil_lt_add_one hargument
      have hCplus : 0 ≤ C + 3 := by positivity
      rw [Nat.cast_add, Nat.cast_ofNat]
      dsimp only [D]
      rw [abs_of_nonneg hC]
      nlinarith [mul_nonneg hCplus (sub_nonneg.mpr hxSq)]
    · have hargument : C * x ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC) hxSqNonneg
      have hceiling : Nat.ceil (C * x ^ 2) = 0 :=
        Nat.ceil_eq_zero.mpr hargument
      rw [hceiling, Nat.zero_add, Nat.cast_ofNat]
      dsimp only [D]
      have hcoefficient : 0 ≤ |C| + 3 := by positivity
      have hthree : (3 : ℝ) ≤ |C| + 3 := by linarith [abs_nonneg C]
      have hproduct : (3 : ℝ) * 1 ≤ (|C| + 3) * x ^ 2 :=
        mul_le_mul hthree hxSq hzeroOne hcoefficient
      nlinarith
  have hrefreshRaw := refreshPeriod_le_sqrt_add_one K hK
  have hDsq : D ≤ D ^ 2 := by nlinarith
  have hKSquare : (K : ℝ) ≤ (D * x) ^ 2 := by
    calc
      (K : ℝ) ≤ D * x ^ 2 := hKBound
      _ ≤ D ^ 2 * x ^ 2 :=
        mul_le_mul_of_nonneg_right hDsq hxSqNonneg
      _ = (D * x) ^ 2 := by ring
  have hsqrtK : Real.sqrt K ≤ D * x := by
    have hsqrtNonneg := Real.sqrt_nonneg (K : ℝ)
    have hsqrtSquare := Real.sq_sqrt hKNonneg
    have hDxNonneg : 0 ≤ D * x := mul_nonneg hDNonneg hxNonneg
    nlinarith
  have hrefreshBound :
      ((SPIDER.refreshPeriod K : ℕ) : ℝ) ≤ (D + 1) * x := by
    calc
      ((SPIDER.refreshPeriod K : ℕ) : ℝ) ≤ Real.sqrt K + 1 := hrefreshRaw
      _ ≤ D * x + 1 := by
        simpa only [add_comm] using add_le_add_right hsqrtK 1
      _ ≤ (D + 1) * x := by nlinarith
  have hinnerRaw := innerBatchSize_le_linear h oracle params K
  have hinnerBound :
      ((innerBatch : ℕ) : ℝ) ≤
        (A * (D + 1) + 1) * x := by
    calc
      ((innerBatch : ℕ) : ℝ) ≤
          A * (SPIDER.refreshPeriod K : ℕ) + 1 := by
        simpa only [A, innerBatch] using hinnerRaw
      _ ≤ A * ((D + 1) * x) + 1 := by
        gcongr
      _ ≤ (A * (D + 1) + 1) * x := by
        nlinarith [mul_nonneg hA (add_nonneg hDNonneg zero_le_one)]
  have hcountNat := Trajectory.gradientEvaluationCount_le_schedule LALM.Parameters.positivePenaltyParameters params
    (LALM.Base.errorStepConstant h params) K hK (run ε)
  have hcountReal :
      ((Trajectory.gradientEvaluationCount (run ε) K : ℕ) : ℝ) ≤
        ((SPIDER.refreshPeriod K : ℕ) : ℝ) * K +
          2 * K * (innerBatch : ℕ) := by
    exact_mod_cast hcountNat
  have hrefreshNonneg :
      0 ≤ ((SPIDER.refreshPeriod K : ℕ) : ℝ) := Nat.cast_nonneg _
  have hinnerNonneg :
      0 ≤ ((innerBatch : ℕ) : ℝ) := Nat.cast_nonneg _
  have hrefreshWork :
      ((SPIDER.refreshPeriod K : ℕ) : ℝ) * K ≤
        ((D + 1) * x) * (D * x ^ 2) := by
    exact mul_le_mul hrefreshBound hKBound hKNonneg
      (mul_nonneg (add_nonneg hDNonneg zero_le_one) hxNonneg)
  have hinnerCoefficientNonneg : 0 ≤ A * (D + 1) + 1 := by
    positivity
  have hinnerWork :
      (2 : ℝ) * K * (innerBatch : ℕ) ≤
        2 * (D * x ^ 2) * ((A * (D + 1) + 1) * x) := by
    gcongr
  have hcountBound :
      ((Trajectory.gradientEvaluationCount (run ε) K : ℕ) : ℝ) ≤ M * x ^ 3 := by
    calc
      ((Trajectory.gradientEvaluationCount (run ε) K : ℕ) : ℝ) ≤
          ((SPIDER.refreshPeriod K : ℕ) : ℝ) * K +
            2 * K * (innerBatch : ℕ) := hcountReal
      _ ≤ ((D + 1) * x) * (D * x ^ 2) +
          2 * (D * x ^ 2) * ((A * (D + 1) + 1) * x) :=
        add_le_add hrefreshWork hinnerWork
      _ = M * x ^ 3 := by
        dsimp only [M]
        ring
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hxNonneg 3)]
  simpa only [K, x] using hcountBound

/-- With the canonical stochastic iteration budget, the
constraint-evaluation count is `O(ε⁻²)` as `ε → 0⁺`. -/
theorem constraintEvaluationCount_isBigO
    (run : ∀ ε : ℝ≥0, ScheduledTrajectory h oracle ℙ x₀ multiplier₀
      LALM.Parameters.positivePenaltyParameters params (LALM.Base.errorStepConstant h params)
      (StochasticComplexity.iterationBudget (StochasticComplexity.complexityConstant
        (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound) oracle.noiseLevel
        (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params)) ε)) :
    (fun ε : ℝ≥0 ↦
      (Trajectory.constraintEvaluationCount (run ε)
        (StochasticComplexity.iterationBudget
          (StochasticComplexity.complexityConstant
            (LALM.stochasticResidualConstant h params.delta params.beta params.rho
              params.multiplierBound) oracle.noiseLevel
            (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params)) ε) : ℝ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  -- The counter specification reduces the claim to the shared ceiling budget.
  simpa only [Trajectory.constraintEvaluationCount_spec] using
    StochasticComplexity.iterationBudget_isBigO (StochasticComplexity.complexityConstant
        (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound) oracle.noiseLevel
        (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params))

/-- With the canonical stochastic iteration budget, the
constraint-Jacobian evaluation count is `O(ε⁻²)` as `ε → 0⁺`. -/
theorem jacobianEvaluationCount_isBigO
    (run : ∀ ε : ℝ≥0, ScheduledTrajectory h oracle ℙ x₀ multiplier₀
      LALM.Parameters.positivePenaltyParameters params (LALM.Base.errorStepConstant h params)
      (StochasticComplexity.iterationBudget (StochasticComplexity.complexityConstant
        (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound) oracle.noiseLevel
        (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params)) ε)) :
    (fun ε : ℝ≥0 ↦
      (Trajectory.jacobianEvaluationCount (run ε)
        (StochasticComplexity.iterationBudget
          (StochasticComplexity.complexityConstant
            (LALM.stochasticResidualConstant h params.delta params.beta params.rho
              params.multiplierBound) oracle.noiseLevel
            (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params)) ε) : ℝ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  -- One Jacobian evaluation is recorded for each transition in the budget.
  simpa only [Trajectory.jacobianEvaluationCount_spec] using
    StochasticComplexity.iterationBudget_isBigO (StochasticComplexity.complexityConstant
        (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound) oracle.noiseLevel
        (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params))

/-- With the canonical stochastic iteration budget, the
Jacobian-induced linear-system solve count is `O(ε⁻²)` as `ε → 0⁺`. -/
theorem linearSystemSolveCount_isBigO
    (run : ∀ ε : ℝ≥0, ScheduledTrajectory h oracle ℙ x₀ multiplier₀
      LALM.Parameters.positivePenaltyParameters params (LALM.Base.errorStepConstant h params)
      (StochasticComplexity.iterationBudget (StochasticComplexity.complexityConstant
        (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound) oracle.noiseLevel
        (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params)) ε)) :
    (fun ε : ℝ≥0 ↦
      (Trajectory.linearSystemSolveCount (run ε)
        (StochasticComplexity.iterationBudget
          (StochasticComplexity.complexityConstant
            (LALM.stochasticResidualConstant h params.delta params.beta params.rho
              params.multiplierBound) oracle.noiseLevel
            (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params)) ε) : ℝ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  -- One exact Jacobian-induced solve is recorded for each transition.
  simpa only [Trajectory.linearSystemSolveCount_spec] using
    StochasticComplexity.iterationBudget_isBigO (StochasticComplexity.complexityConstant
        (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound) oracle.noiseLevel
        (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params))

end LALM.StochasticRun

end

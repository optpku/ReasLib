/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.Trace
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.IterationBudget
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionStochasticSchedule
public import ReasLib.Optimization.Algorithms.SPIDER.Schedule
public import ReasLib.Analysis.Asymptotics.NatCeil
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oracle and solve counts for scheduled corrected runs

The gradient-evaluation count is bounded by the refresh work plus the
work of evaluating both points in each SPIDER difference batch. At a
horizon given by the ceiling of a fixed multiple of `ε⁻²` plus two,
the scheduled gradient count is `O(ε⁻³)` as positive `ε` tends to zero.

The constraint and Jacobian evaluation counts and the primal and
second-order correction solve counts are each `O(ε⁻²)`.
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

/-- Among the first `K` indices, at most `q` are
divisible by `q` when `K ≤ q ^ 2`. -/
private lemma refreshIndexCard_le
    (K q : ℕ) (hq : 0 < q) (hKq : K ≤ q * q) :
    ((Finset.range K).filter (fun k ↦ k % q = 0)).card ≤ q := by
  -- Division by `q` injects the refresh indices into `Finset.range q`.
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
      have hxrepr := Nat.div_add_mod x q
      have hyrepr := Nat.div_add_mod y q
      calc
        x = q * (x / q) + x % q := hxrepr.symm
        _ = q * (x / q) := by rw [hx'.2, Nat.add_zero]
        _ = q * (y / q) := by rw [hxy]
        _ = q * (y / q) + y % q := by rw [hy'.2, Nat.add_zero]
        _ = y := hyrepr
  simpa only [Finset.card_range] using hcard

/-- The corrected scheduled inner batch is bounded by
its real linear expression in the refresh period. -/
private lemma innerBatchSize_le_linear
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : Parameters h x₀ multiplier₀) (K : ℕ) :
    ((SPIDER.Correction.innerBatchSize h oracle params K : ℕ) : ℝ) ≤
      2 * errorStepConstant h params * oracle.meanSquareLipschitz ^ 2 *
        displacementFactor h params.delta ^ 2 * (SPIDER.refreshPeriod K : ℕ) + 1 := by
  -- Bound both branches of the defining maximum by the ceiling expression plus one.
  let A : ℝ :=
    2 * errorStepConstant h params * oracle.meanSquareLipschitz ^ 2 *
      displacementFactor h params.delta ^ 2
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
  rw [SPIDER.Correction.innerBatchSize_coe, Nat.cast_max]
  apply max_le
  · simpa only [A, Nat.cast_one] using honeLe
  · dsimp only [A] at hceiling ⊢
    exact hceiling.le

/-- The corrected scheduled gradient counter is
bounded by the refresh work plus all inner-update work. -/
theorem gradientEvaluationCount_le_schedule
    (K : ℕ) (hK : 2 ≤ K)
    (run : ScheduledRun h oracle ℙ x₀ multiplier₀ params K) :
    run.gradientEvaluationCount K ≤
      (SPIDER.refreshPeriod K : ℕ) * K +
        2 * K * (SPIDER.Correction.innerBatchSize h oracle params K : ℕ) := by
  -- Count refresh indices and then bound every nonrefresh transition uniformly.
  have hq : 0 < (SPIDER.refreshPeriod K : ℕ) :=
    (SPIDER.refreshPeriod K).pos
  have hrefreshCard := refreshIndexCard_le K (SPIDER.refreshPeriod K)
    hq (SPIDER.iteration_le_refreshPeriod_sq K hK)
  calc
    run.gradientEvaluationCount K =
        ∑ k ∈ Finset.range K,
          if k % (SPIDER.refreshPeriod K : ℕ) = 0 then
            (SPIDER.refreshBatchSize K : ℕ)
          else 2 * (SPIDER.Correction.innerBatchSize h oracle params K : ℕ) :=
      run.gradientEvaluationCount_spec K
    _ ≤ ∑ k ∈ Finset.range K,
        ((if k % (SPIDER.refreshPeriod K : ℕ) = 0 then
            (SPIDER.refreshBatchSize K : ℕ) else 0) +
          2 * (SPIDER.Correction.innerBatchSize h oracle params K : ℕ)) := by
      apply Finset.sum_le_sum
      intro k hk
      split
      · omega
      · omega
    _ = ((Finset.range K).filter
          (fun k ↦ k % (SPIDER.refreshPeriod K : ℕ) = 0)).card *
          (SPIDER.refreshBatchSize K : ℕ) +
        K * (2 * (SPIDER.Correction.innerBatchSize h oracle params K : ℕ)) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_id]
    _ ≤ (SPIDER.refreshPeriod K : ℕ) * K +
        K * (2 * (SPIDER.Correction.innerBatchSize h oracle params K : ℕ)) := by
      rw [SPIDER.refreshBatchSize_coe K hK]
      exact add_le_add (Nat.mul_le_mul_right K hrefreshCard) le_rfl
    _ = (SPIDER.refreshPeriod K : ℕ) * K +
        2 * K * (SPIDER.Correction.innerBatchSize h oracle params K : ℕ) := by
      ring

/-- The corrected SPIDER gradient count at a ceiling horizon of a fixed
multiple of `ε⁻²` plus two is `O(ε⁻³)`. -/
theorem gradientEvaluationCount_isBigO_of_natCeil (C : ℝ)
    (horizon : ℝ≥0 → ℕ)
    (hbudget : ∀ ε, horizon ε = Nat.ceil (C * (ε : ℝ)⁻¹ ^ 2) + 2)
    (run : ∀ ε : ℝ≥0, ScheduledRun h oracle ℙ x₀ multiplier₀ params (horizon ε)) :
    (fun ε : ℝ≥0 ↦ ((run ε).gradientEvaluationCount (horizon ε) : ℝ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 3 := by
  -- Package the fixed corrected schedule coefficients into one asymptotic bound.
  let D : ℝ := |C| + 3
  let A : ℝ :=
    2 * errorStepConstant h params * oracle.meanSquareLipschitz ^ 2 *
      displacementFactor h params.delta ^ 2
  let M : ℝ := D * ((D + 1) + 2 * (A * (D + 1) + 1))
  refine Asymptotics.IsBigO.of_bound M ?_
  have hzeroLtOne : (0 : ℝ≥0) < 1 := by norm_num
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hzeroLtOne)] with ε hεpos hεone
  let x : ℝ := (ε : ℝ)⁻¹
  let K : ℕ := horizon ε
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
    rw [hbudget ε]
    omega
  have hKNonneg : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
  have hzeroOne : (0 : ℝ) ≤ 1 := by norm_num
  -- The ceiling budget is at most a fixed multiple of `ε⁻²` near zero.
  have hKBound : (K : ℝ) ≤ D * x ^ 2 := by
    dsimp only [K]
    rw [hbudget ε]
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
  -- Convert the quadratic horizon bound into linear refresh and inner-batch bounds.
  have hrefreshRaw := SPIDER.refreshPeriod_le_sqrt_add_one K hK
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
      ((SPIDER.Correction.innerBatchSize h oracle params K : ℕ) : ℝ) ≤
        (A * (D + 1) + 1) * x := by
    calc
      ((SPIDER.Correction.innerBatchSize h oracle params K : ℕ) : ℝ) ≤
          A * (SPIDER.refreshPeriod K : ℕ) + 1 := by
        simpa only [A] using hinnerRaw
      _ ≤ A * ((D + 1) * x) + 1 := by
        gcongr
      _ ≤ (A * (D + 1) + 1) * x := by
        nlinarith [mul_nonneg hA (add_nonneg hDNonneg zero_le_one)]
  -- Insert the combinatorial counter bound and collect the cubic terms.
  have hcountNat := gradientEvaluationCount_le_schedule K hK (run ε)
  have hcountReal :
      (((run ε).gradientEvaluationCount K : ℕ) : ℝ) ≤
        ((SPIDER.refreshPeriod K : ℕ) : ℝ) * K +
          2 * K * (SPIDER.Correction.innerBatchSize h oracle params K : ℕ) := by
    exact_mod_cast hcountNat
  have hrefreshNonneg :
      0 ≤ ((SPIDER.refreshPeriod K : ℕ) : ℝ) := Nat.cast_nonneg _
  have hinnerNonneg :
      0 ≤ ((SPIDER.Correction.innerBatchSize h oracle params K : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  have hrefreshWork :
      ((SPIDER.refreshPeriod K : ℕ) : ℝ) * K ≤
        ((D + 1) * x) * (D * x ^ 2) := by
    exact mul_le_mul hrefreshBound hKBound hKNonneg
      (mul_nonneg (add_nonneg hDNonneg zero_le_one) hxNonneg)
  have hinnerCoefficientNonneg : 0 ≤ A * (D + 1) + 1 := by positivity
  have hinnerWork :
      (2 : ℝ) * K * (SPIDER.Correction.innerBatchSize h oracle params K : ℕ) ≤
        2 * (D * x ^ 2) * ((A * (D + 1) + 1) * x) := by
    gcongr
  have hcountBound :
      (((run ε).gradientEvaluationCount K : ℕ) : ℝ) ≤ M * x ^ 3 := by
    calc
      (((run ε).gradientEvaluationCount K : ℕ) : ℝ) ≤
          ((SPIDER.refreshPeriod K : ℕ) : ℝ) * K +
            2 * K * (SPIDER.Correction.innerBatchSize h oracle params K : ℕ) :=
        hcountReal
      _ ≤ ((D + 1) * x) * (D * x ^ 2) +
          2 * (D * x ^ 2) * ((A * (D + 1) + 1) * x) :=
        add_le_add hrefreshWork hinnerWork
      _ = M * x ^ 3 := by
        dsimp only [M]
        ring
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hxNonneg 3)]
  simpa only [K, x] using hcountBound

/-- The corrected stochastic-gradient count under the SPIDER
schedule is `O(ε⁻³)`. -/
theorem gradientEvaluationCount_isBigO
    (run : ∀ ε : ℝ≥0, ScheduledRun h oracle ℙ x₀ multiplier₀
      params (stochasticIterationBudget h oracle params ε)) :
    (fun ε : ℝ≥0 ↦ ((run ε).gradientEvaluationCount
      (stochasticIterationBudget h oracle params ε) : ℝ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 3 := by
  exact gradientEvaluationCount_isBigO_of_natCeil (stochasticComplexityConstant h oracle params)
    (stochasticIterationBudget h oracle params) (stochasticIterationBudget_def h oracle params) run

/-- The corrected stochastic constraint-evaluation count is
`O(ε⁻²)`. -/
theorem constraintEvaluationCount_isBigO
    (run : ∀ ε : ℝ≥0, ScheduledRun h oracle ℙ x₀ multiplier₀
      params (stochasticIterationBudget h oracle params ε)) :
    (fun ε : ℝ≥0 ↦ ((run ε).constraintEvaluationCount
      (stochasticIterationBudget h oracle params ε) : ℝ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  -- Insert the two deterministic constraint evaluations charged per transition.
  have hbudget :=
    Asymptotics.natCeil_mul_inv_sq_add_two_isBigO (stochasticComplexityConstant h oracle params)
  have hscaled := hbudget.const_mul_left (2 : ℝ)
  simpa only [constraintEvaluationCount_spec, stochasticIterationBudget_def,
    Nat.cast_mul, Nat.cast_ofNat] using hscaled

/-- The corrected stochastic Jacobian-evaluation count is
`O(ε⁻²)`. -/
theorem jacobianEvaluationCount_isBigO
    (run : ∀ ε : ℝ≥0, ScheduledRun h oracle ℙ x₀ multiplier₀
      params (stochasticIterationBudget h oracle params ε)) :
    (fun ε : ℝ≥0 ↦ ((run ε).jacobianEvaluationCount
      (stochasticIterationBudget h oracle params ε) : ℝ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  -- Insert the two deterministic Jacobian evaluations charged per transition.
  have hbudget :=
    Asymptotics.natCeil_mul_inv_sq_add_two_isBigO (stochasticComplexityConstant h oracle params)
  have hscaled := hbudget.const_mul_left (2 : ℝ)
  simpa only [jacobianEvaluationCount_spec, stochasticIterationBudget_def,
    Nat.cast_mul, Nat.cast_ofNat] using hscaled

/-- The corrected stochastic primal-solve count is
`O(ε⁻²)`. -/
theorem primalSolveCount_isBigO
    (run : ∀ ε : ℝ≥0, ScheduledRun h oracle ℙ x₀ multiplier₀
      params (stochasticIterationBudget h oracle params ε)) :
    (fun ε : ℝ≥0 ↦ ((run ε).primalSolveCount
      (stochasticIterationBudget h oracle params ε) : ℝ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  -- Normalize the opaque counter and budget through their owner-side equations.
  simpa only [primalSolveCount_spec, stochasticIterationBudget_def] using
      Asymptotics.natCeil_mul_inv_sq_add_two_isBigO (stochasticComplexityConstant h oracle params)

/-- The corrected stochastic correction-solve count is
`O(ε⁻²)`. -/
theorem correctionSolveCount_isBigO
    (run : ∀ ε : ℝ≥0, ScheduledRun h oracle ℙ x₀ multiplier₀
      params (stochasticIterationBudget h oracle params ε)) :
    (fun ε : ℝ≥0 ↦ ((run ε).correctionSolveCount
      (stochasticIterationBudget h oracle params ε) : ℝ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  -- Normalize the opaque counter and budget through their owner-side equations.
  simpa only [correctionSolveCount_spec, stochasticIterationBudget_def] using
      Asymptotics.natCeil_mul_inv_sq_add_two_isBigO (stochasticComplexityConstant h oracle params)

end StochasticRun

end LALM.Correction

end

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.GeometricMean
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative accuracy for the barrier subgradient method

The explicit rate term `δ_k` multiplies a sum of square-root and reciprocal
terms in `k + 1` by a logarithmic factor. It is positive for a positive barrier
parameter and tends to zero for each fixed nonnegative barrier parameter.

If the average logarithmic loss relative to a positive reference value `ψ⋆`
is bounded by `δ_k`, the geometric mean of the iterate values is at least
`ψ⋆ exp(-δ_k)` and hence at least `ψ⋆ (1 - δ_k)`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization* (2004), Chapter 7.
-/

open scoped BigOperators

universe u

/-- The explicit rate term
`δ_k = 2 (√(ν / (k + 1)) + ν / (k + 1))
  (1 + log (2 + (3 / 2) √(ν (k + 1))))`
from the relative-accuracy estimate for the barrier subgradient method. -/
@[expose] public noncomputable def barrierSubgradientRelativeAccuracyDelta (ν : ℝ) (k : ℕ) : ℝ :=
  2 * (Real.sqrt (ν / ((k : ℝ) + 1)) + ν / ((k : ℝ) + 1)) *
    (1 + Real.log (2 + (3 / 2 : ℝ) * Real.sqrt (ν * ((k : ℝ) + 1))))

/-- The explicit relative-accuracy rate is positive whenever the barrier parameter `ν` is
positive. -/
public theorem barrierSubgradientRelativeAccuracyDelta_pos {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    0 < barrierSubgradientRelativeAccuracyDelta ν k := by
  have hk_pos : 0 < ((k : ℝ) + 1) := Nat.cast_add_one_pos k
  have hratio_pos : 0 < ν / ((k : ℝ) + 1) := div_pos hν hk_pos
  have hsqrt_ratio_pos : 0 < Real.sqrt (ν / ((k : ℝ) + 1)) := Real.sqrt_pos.2 hratio_pos
  have hfirst_factor_pos :
      0 < Real.sqrt (ν / ((k : ℝ) + 1)) + ν / ((k : ℝ) + 1) :=
    add_pos hsqrt_ratio_pos hratio_pos
  have hsqrt_nonneg : 0 ≤ Real.sqrt (ν * ((k : ℝ) + 1)) := Real.sqrt_nonneg _
  have hlog_arg_ge_two :
      (2 : ℝ) ≤ 2 + (3 / 2 : ℝ) * Real.sqrt (ν * ((k : ℝ) + 1)) := by
    nlinarith
  have hlog_nonneg :
      0 ≤ Real.log (2 + (3 / 2 : ℝ) * Real.sqrt (ν * ((k : ℝ) + 1))) := by
    have hlog_arg_ge_one :
        (1 : ℝ) ≤ 2 + (3 / 2 : ℝ) * Real.sqrt (ν * ((k : ℝ) + 1)) := by
      linarith
    apply Real.log_nonneg
    exact hlog_arg_ge_one
  have hthird_factor_pos :
      0 < 1 + Real.log (2 + (3 / 2 : ℝ) * Real.sqrt (ν * ((k : ℝ) + 1))) := by
    linarith
  -- The explicit rate is a product of three positive factors.
  unfold barrierSubgradientRelativeAccuracyDelta
  exact mul_pos (mul_pos zero_lt_two hfirst_factor_pos) hthird_factor_pos

variable {X : Type u}

/-- If the averaged logarithmic loss relative to the positive reference value `ψ⋆` is at most
`δ_k`, exponentiating gives the geometric-mean lower bound
`[∏_{i=0}^k ψ(x_i)]^(1 / (k + 1)) ≥ ψ⋆ exp(-δ_k)`. -/
public theorem positiveIterateGeometricMean_ge_optimal_mul_exp_neg_rate_of_log_rate
    (ψ : X → {r : ℝ // 0 < r}) (x : ℕ → X)
    (ψStar : {r : ℝ // 0 < r}) {ν : ℝ} (k : ℕ)
    (hlog_rate :
      Real.log (ψStar : ℝ) -
          (Finset.sum (Finset.range (k + 1)) fun i ↦ Real.log (ψ (x i) : ℝ)) /
            ((k : ℝ) + 1) ≤
        barrierSubgradientRelativeAccuracyDelta ν k) :
    positiveIterateGeometricMean ψ x k ≥
      (ψStar : ℝ) * Real.exp (-barrierSubgradientRelativeAccuracyDelta ν k) := by
  have havg_lower :
      Real.log (ψStar : ℝ) - barrierSubgradientRelativeAccuracyDelta ν k ≤
        (Finset.sum (Finset.range (k + 1)) fun i ↦ Real.log (ψ (x i) : ℝ)) /
          ((k : ℝ) + 1) := by
    linarith
  have hexp :
      Real.exp (Real.log (ψStar : ℝ) - barrierSubgradientRelativeAccuracyDelta ν k) ≤
        positiveIterateGeometricMean ψ x k := by
    -- Exponentiating preserves the averaged-log inequality and lands on the geometric mean.
    calc
      Real.exp (Real.log (ψStar : ℝ) - barrierSubgradientRelativeAccuracyDelta ν k) ≤
          Real.exp
            ((Finset.sum (Finset.range (k + 1)) fun i ↦ Real.log (ψ (x i) : ℝ)) /
              ((k : ℝ) + 1)) :=
        Real.exp_le_exp_of_le havg_lower
      _ = positiveIterateGeometricMean ψ x k := by
        rw [positiveIterateGeometricMean_eq_exp_average_log]
  have hleft :
      Real.exp (Real.log (ψStar : ℝ) - barrierSubgradientRelativeAccuracyDelta ν k) =
        (ψStar : ℝ) * Real.exp (-barrierSubgradientRelativeAccuracyDelta ν k) := by
    -- Split the exponential of the sum `log ψ⋆ + (-δ_k)` into the positive reference value and the rate.
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log ψStar.property]
  simpa [hleft] using hexp

-- Proof sketch: apply the logarithmic-average bridge to get the `exp (-δ_k)` bound, then use
-- `1 - δ_k ≤ exp (-δ_k)` to derive the linearized estimate.
/-- If the averaged logarithmic loss of the positive iterates relative to the positive
reference value `ψ⋆` is bounded by the barrier subgradient rate `δ_k`, then the geometric mean
of the first `k + 1` iterate values is at least `ψ⋆ exp (-δ_k)` and therefore also at least
`ψ⋆ (1 - δ_k)`. -/
public theorem positiveIterateGeometricMean_relative_accuracy_of_log_rate
    (ψ : X → {r : ℝ // 0 < r}) (x : ℕ → X)
    (ψStar : {r : ℝ // 0 < r}) {ν : ℝ} (k : ℕ)
    (hlog_rate :
      Real.log (ψStar : ℝ) -
          (Finset.sum (Finset.range (k + 1)) fun i ↦ Real.log (ψ (x i) : ℝ)) /
            ((k : ℝ) + 1) ≤
        barrierSubgradientRelativeAccuracyDelta ν k) :
    positiveIterateGeometricMean ψ x k ≥
        (ψStar : ℝ) * Real.exp (-barrierSubgradientRelativeAccuracyDelta ν k) ∧
      positiveIterateGeometricMean ψ x k ≥
        (ψStar : ℝ) * (1 - barrierSubgradientRelativeAccuracyDelta ν k) := by
  have hexp_bound :
      positiveIterateGeometricMean ψ x k ≥
        (ψStar : ℝ) * Real.exp (-barrierSubgradientRelativeAccuracyDelta ν k) :=
    positiveIterateGeometricMean_ge_optimal_mul_exp_neg_rate_of_log_rate ψ x ψStar k hlog_rate
  have hlinear_le :
      (ψStar : ℝ) * (1 - barrierSubgradientRelativeAccuracyDelta ν k) ≤
        (ψStar : ℝ) * Real.exp (-barrierSubgradientRelativeAccuracyDelta ν k) := by
    exact mul_le_mul_of_nonneg_left
      (Real.one_sub_le_exp_neg (barrierSubgradientRelativeAccuracyDelta ν k))
      ψStar.property.le
  constructor
  · exact hexp_bound
  · exact le_trans hlinear_le hexp_bound

/-- When `ν > 0`, the square-root growth term
`√(ν (N + 1))` tends to `∞`. -/
private lemma barrier_rate_sqrt_argument_tendsto_atTop {ν : NNReal} (hν : 0 < (ν : ℝ)) :
    Filter.Tendsto
      (fun N : ℕ ↦ Real.sqrt ((ν : ℝ) * ((N : ℝ) + 1)))
      Filter.atTop Filter.atTop := by
  -- The factor `N + 1` tends to `∞`, so multiplying by the positive constant `ν` preserves this.
  have hNp1 : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) Filter.atTop Filter.atTop := by
    simpa using
      tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 1))
  have hmul : Filter.Tendsto
      (fun N : ℕ ↦ (ν : ℝ) * ((N : ℝ) + 1))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hν hNp1
  -- Taking square roots preserves divergence to `∞` on nonnegative reals.
  exact Real.tendsto_sqrt_atTop.comp hmul

/-- The ratio `(1 + log w_N) / w_N` vanishes for the affine-sqrt growth
term `w_N = 2 + (3 / 2) √(ν (N + 1))`. -/
private lemma one_add_log_affine_sqrt_rate_div_self_tendsto_zero {ν : NNReal} (hν : 0 < (ν : ℝ)) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (1 + Real.log (2 + (3 / 2 : ℝ) * Real.sqrt ((ν : ℝ) * ((N : ℝ) + 1)))) /
          (2 + (3 / 2 : ℝ) * Real.sqrt ((ν : ℝ) * ((N : ℝ) + 1))))
      Filter.atTop (nhds 0) := by
  let w : ℕ → ℝ := fun N ↦ 2 + (3 / 2 : ℝ) * Real.sqrt ((ν : ℝ) * ((N : ℝ) + 1))
  have hw_atTop : Filter.Tendsto w Filter.atTop Filter.atTop := by
    have hscaled : Filter.Tendsto
        (fun N : ℕ ↦ (3 / 2 : ℝ) * Real.sqrt ((ν : ℝ) * ((N : ℝ) + 1)))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity)
        (barrier_rate_sqrt_argument_tendsto_atTop hν)
    -- Adding a constant preserves divergence to `∞`.
    simpa [w] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ (2 : ℝ)) Filter.atTop (nhds 2)).add_atTop
        hscaled
  have hInv : Filter.Tendsto (fun N : ℕ ↦ 1 / w N) Filter.atTop (nhds 0) := by
    -- The reciprocal of an `atTop` function vanishes.
    simpa [Function.comp_def, w, one_div, one_mul] using
      (tendsto_mul_add_inv_atTop_nhds_zero (1 : ℝ) 0 one_ne_zero).comp hw_atTop
  have hLogDiv : Filter.Tendsto (fun N : ℕ ↦ Real.log (w N) / w N) Filter.atTop (nhds 0) := by
    -- The logarithm is negligible compared with linear growth.
    simpa [Function.comp_def, w, one_mul] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hw_atTop
  have hSum : Filter.Tendsto
      (fun N : ℕ ↦ 1 / w N + Real.log (w N) / w N)
      Filter.atTop (nhds 0) := by
    simpa using hInv.add hLogDiv
  refine Filter.Tendsto.congr' ?_ hSum
  exact Filter.Eventually.of_forall fun N ↦ by
    simp [w, add_div, one_div]

/-- The small prefactor `√(ν / (N + 1))` tends to `0`. -/
private lemma barrier_rate_small_prefactor_tendsto_zero {ν : NNReal} :
    Filter.Tendsto
      (fun N : ℕ ↦ Real.sqrt ((ν : ℝ) / ((N : ℝ) + 1)))
      Filter.atTop (nhds 0) := by
  have hdiv : Filter.Tendsto
      (fun N : ℕ ↦ (ν : ℝ) / ((N : ℝ) + 1))
      Filter.atTop (nhds 0) := by
    -- The factor `(N + 1)⁻¹` tends to `0`, so scaling by `ν` still tends to `0`.
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (ν : ℝ))
  -- Square root is continuous at `0`.
  simpa only [Function.comp_def, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hdiv

/-- The normalized affine-square-root factor
`√(ν / (N + 1)) * (2 + (3 / 2) √(ν (N + 1)))` converges to `(3 / 2) ν`. -/
private lemma sqrtPrefactor_mul_affineSqrtRate_tendsto {ν : NNReal} :
    Filter.Tendsto
      (fun N : ℕ ↦
        Real.sqrt ((ν : ℝ) / ((N : ℝ) + 1)) *
          (2 + (3 / 2 : ℝ) * Real.sqrt ((ν : ℝ) * ((N : ℝ) + 1))))
      Filter.atTop (nhds ((3 / 2 : ℝ) * (ν : ℝ))) := by
  have hsmall := barrier_rate_small_prefactor_tendsto_zero (ν := ν)
  have hrewrite :
      ∀ N : ℕ,
        Real.sqrt ((ν : ℝ) / ((N : ℝ) + 1)) *
            (2 + (3 / 2 : ℝ) * Real.sqrt ((ν : ℝ) * ((N : ℝ) + 1))) =
          2 * Real.sqrt ((ν : ℝ) / ((N : ℝ) + 1)) + (3 / 2 : ℝ) * (ν : ℝ) := by
    intro N
    have hratio_nonneg : 0 ≤ (ν : ℝ) / ((N : ℝ) + 1) := by
      exact div_nonneg (NNReal.coe_nonneg ν) (Nat.cast_add_one_pos N).le
    have hmix :
        Real.sqrt ((ν : ℝ) / ((N : ℝ) + 1)) *
            Real.sqrt ((ν : ℝ) * ((N : ℝ) + 1)) =
          (ν : ℝ) := by
      have hinside :
          ((ν : ℝ) / ((N : ℝ) + 1)) * ((ν : ℝ) * ((N : ℝ) + 1)) = (ν : ℝ) ^ 2 := by
        field_simp [show ((N : ℝ) + 1) ≠ 0 by positivity]
      -- Collapse the mixed product of square roots to the constant `ν`.
      calc
        Real.sqrt ((ν : ℝ) / ((N : ℝ) + 1)) *
            Real.sqrt ((ν : ℝ) * ((N : ℝ) + 1)) =
          Real.sqrt (((ν : ℝ) / ((N : ℝ) + 1)) * ((ν : ℝ) * ((N : ℝ) + 1))) := by
            rw [← Real.sqrt_mul hratio_nonneg ((ν : ℝ) * ((N : ℝ) + 1))]
        _ = Real.sqrt ((ν : ℝ) ^ 2) := by
            rw [hinside]
        _ = (ν : ℝ) := by
            rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (NNReal.coe_nonneg ν)]
    -- Expand the affine factor and use the mixed-product identity.
    calc
      Real.sqrt ((ν : ℝ) / ((N : ℝ) + 1)) *
          (2 + (3 / 2 : ℝ) * Real.sqrt ((ν : ℝ) * ((N : ℝ) + 1))) =
        2 * Real.sqrt ((ν : ℝ) / ((N : ℝ) + 1)) +
          (3 / 2 : ℝ) *
            (Real.sqrt ((ν : ℝ) / ((N : ℝ) + 1)) *
              Real.sqrt ((ν : ℝ) * ((N : ℝ) + 1))) := by
          ring
      _ = 2 * Real.sqrt ((ν : ℝ) / ((N : ℝ) + 1)) + (3 / 2 : ℝ) * (ν : ℝ) := by
          rw [hmix]
  have hscaled :
      Filter.Tendsto
        (fun N : ℕ ↦ 2 * Real.sqrt ((ν : ℝ) / ((N : ℝ) + 1)))
        Filter.atTop (nhds (2 * 0)) :=
    (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ (2 : ℝ)) Filter.atTop (nhds 2)).mul hsmall
  have hsum :
      Filter.Tendsto
        (fun N : ℕ ↦ 2 * Real.sqrt ((ν : ℝ) / ((N : ℝ) + 1)) + (3 / 2 : ℝ) * (ν : ℝ))
        Filter.atTop (nhds (2 * 0 + (3 / 2 : ℝ) * (ν : ℝ))) := by
    -- The vanishing square-root term leaves only the constant limit.
    exact hscaled.add (tendsto_const_nhds : Filter.Tendsto
      (fun _ : ℕ ↦ (3 / 2 : ℝ) * (ν : ℝ))
      Filter.atTop (nhds ((3 / 2 : ℝ) * (ν : ℝ))))
  refine Filter.Tendsto.congr' (Filter.Eventually.of_forall fun N ↦ (hrewrite N).symm) ?_
  simpa using hsum

/-- The dominant term
`√(ν / (N + 1)) (1 + log (2 + (3 / 2) √(ν (N + 1))))` tends to `0`. -/
private lemma sqrt_prefactor_mul_log_term_tendsto_zero {ν : NNReal} (hν : 0 < (ν : ℝ)) :
    Filter.Tendsto
      (fun N : ℕ ↦
        Real.sqrt ((ν : ℝ) / ((N : ℝ) + 1)) *
          (1 + Real.log (2 + (3 / 2 : ℝ) * Real.sqrt ((ν : ℝ) * ((N : ℝ) + 1)))))
      Filter.atTop (nhds 0) := by
  let w : ℕ → ℝ := fun N ↦ 2 + (3 / 2 : ℝ) * Real.sqrt ((ν : ℝ) * ((N : ℝ) + 1))
  have hratio := one_add_log_affine_sqrt_rate_div_self_tendsto_zero (ν := ν) hν
  have hfactor := sqrtPrefactor_mul_affineSqrtRate_tendsto (ν := ν)
  have hrewrite :
      ∀ N : ℕ,
        Real.sqrt ((ν : ℝ) / ((N : ℝ) + 1)) * (1 + Real.log (w N)) =
          (Real.sqrt ((ν : ℝ) / ((N : ℝ) + 1)) * w N) *
            ((1 + Real.log (w N)) / w N) := by
    intro N
    have hw_pos : 0 < w N := by
      have hsqrt_nonneg : 0 ≤ Real.sqrt ((ν : ℝ) * ((N : ℝ) + 1)) := Real.sqrt_nonneg _
      positivity
    -- Rewrite the logarithmic term as a bounded factor times the vanishing ratio.
    calc
      Real.sqrt ((ν : ℝ) / ((N : ℝ) + 1)) * (1 + Real.log (w N)) =
        Real.sqrt ((ν : ℝ) / ((N : ℝ) + 1)) * (w N * ((1 + Real.log (w N)) / w N)) := by
          field_simp [hw_pos.ne']
      _ = (Real.sqrt ((ν : ℝ) / ((N : ℝ) + 1)) * w N) *
            ((1 + Real.log (w N)) / w N) := by
          ring
  have hmul :
      Filter.Tendsto
        (fun N : ℕ ↦
          (Real.sqrt ((ν : ℝ) / ((N : ℝ) + 1)) * w N) *
            ((1 + Real.log (w N)) / w N))
        Filter.atTop (nhds (((3 / 2 : ℝ) * (ν : ℝ)) * 0)) := by
    -- A finite normalization factor times a vanishing ratio still vanishes.
    simpa [w] using hfactor.mul hratio
  refine Filter.Tendsto.congr' (Filter.Eventually.of_forall fun N ↦ (hrewrite N).symm) ?_
  simpa using hmul

/-- The smaller summand
`(ν / (N + 1)) (1 + log (2 + (3 / 2) √(ν (N + 1))))` also tends to `0`. -/
private lemma barrierRateRatio_mul_logTerm_tendsto_zero {ν : NNReal} (hν : 0 < (ν : ℝ)) :
    Filter.Tendsto
      (fun N : ℕ ↦
        ((ν : ℝ) / ((N : ℝ) + 1)) *
          (1 + Real.log (2 + (3 / 2 : ℝ) * Real.sqrt ((ν : ℝ) * ((N : ℝ) + 1)))))
      Filter.atTop (nhds 0) := by
  have hsmall := barrier_rate_small_prefactor_tendsto_zero (ν := ν)
  have hdominant := sqrt_prefactor_mul_log_term_tendsto_zero (ν := ν) hν
  have hrewrite :
      ∀ N : ℕ,
        ((ν : ℝ) / ((N : ℝ) + 1)) *
            (1 + Real.log (2 + (3 / 2 : ℝ) * Real.sqrt ((ν : ℝ) * ((N : ℝ) + 1)))) =
          Real.sqrt ((ν : ℝ) / ((N : ℝ) + 1)) *
            (Real.sqrt ((ν : ℝ) / ((N : ℝ) + 1)) *
              (1 + Real.log (2 + (3 / 2 : ℝ) * Real.sqrt ((ν : ℝ) * ((N : ℝ) + 1))))) := by
    intro N
    have hratio_nonneg : 0 ≤ (ν : ℝ) / ((N : ℝ) + 1) := by
      exact div_nonneg (NNReal.coe_nonneg ν) (Nat.cast_add_one_pos N).le
    -- Replace the ratio by the square of its square root.
    calc
      ((ν : ℝ) / ((N : ℝ) + 1)) *
          (1 + Real.log (2 + (3 / 2 : ℝ) * Real.sqrt ((ν : ℝ) * ((N : ℝ) + 1)))) =
        (Real.sqrt ((ν : ℝ) / ((N : ℝ) + 1))) ^ 2 *
          (1 + Real.log (2 + (3 / 2 : ℝ) * Real.sqrt ((ν : ℝ) * ((N : ℝ) + 1)))) := by
          congr 1
          exact (Real.sq_sqrt hratio_nonneg).symm
      _ = Real.sqrt ((ν : ℝ) / ((N : ℝ) + 1)) *
            (Real.sqrt ((ν : ℝ) / ((N : ℝ) + 1)) *
              (1 + Real.log (2 + (3 / 2 : ℝ) * Real.sqrt ((ν : ℝ) * ((N : ℝ) + 1))))) := by
          ring
  refine Filter.Tendsto.congr' (Filter.Eventually.of_forall fun N ↦ (hrewrite N).symm) ?_
  simpa using hsmall.mul hdominant

/-- For each fixed nonnegative barrier parameter `ν`, the explicit barrier subgradient
relative-accuracy rate tends to zero as the horizon tends to infinity. -/
public theorem barrierSubgradientRelativeAccuracyDelta_tendsto_zero
    (ν : NNReal) :
    Filter.Tendsto
      (fun N : ℕ ↦ barrierSubgradientRelativeAccuracyDelta (ν : ℝ) N)
      Filter.atTop (nhds 0) := by
  by_cases hν0 : (ν : ℝ) = 0
  · -- In the degenerate case `ν = 0`, the explicit rate vanishes identically.
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    exact Filter.Eventually.of_forall fun N ↦ by
      simp [barrierSubgradientRelativeAccuracyDelta, hν0]
  · have hν : 0 < (ν : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg ν) (Ne.symm hν0)
    have hdominant := sqrt_prefactor_mul_log_term_tendsto_zero (ν := ν) hν
    have hsecondary := barrierRateRatio_mul_logTerm_tendsto_zero (ν := ν) hν
    have hsum :
        Filter.Tendsto
          (fun N : ℕ ↦
            Real.sqrt ((ν : ℝ) / ((N : ℝ) + 1)) *
                (1 + Real.log (2 + (3 / 2 : ℝ) * Real.sqrt ((ν : ℝ) * ((N : ℝ) + 1))) ) +
              ((ν : ℝ) / ((N : ℝ) + 1)) *
                (1 + Real.log (2 + (3 / 2 : ℝ) * Real.sqrt ((ν : ℝ) * ((N : ℝ) + 1)))))
          Filter.atTop (nhds 0) := by
      -- Both summands vanish, so their sum does too.
      simpa using hdominant.add hsecondary
    have hscaled :
        Filter.Tendsto
          (fun N : ℕ ↦
            2 *
              (Real.sqrt ((ν : ℝ) / ((N : ℝ) + 1)) *
                  (1 + Real.log (2 + (3 / 2 : ℝ) * Real.sqrt ((ν : ℝ) * ((N : ℝ) + 1))) ) +
                ((ν : ℝ) / ((N : ℝ) + 1)) *
                  (1 + Real.log (2 + (3 / 2 : ℝ) * Real.sqrt ((ν : ℝ) * ((N : ℝ) + 1))))))
          Filter.atTop (nhds 0) := by
      -- The outer constant factor preserves the zero limit.
      simpa using
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ (2 : ℝ)) Filter.atTop (nhds 2)).mul
          hsum
    refine Filter.Tendsto.congr' ?_ hscaled
    exact Filter.Eventually.of_forall fun N ↦ by
      -- Expand the rate into the two asymptotically vanishing summands.
      unfold barrierSubgradientRelativeAccuracyDelta
      ring

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren, Chenyi Li, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.MeanInequalities

/-!
# Young's inequality and the weighted Kantorovich inequality

Young's inequality bounds the product of two nonnegative real numbers
using powers whose exponents have reciprocals summing to one. The
weighted Kantorovich inequality bounds the product of the weighted mean
of positive numbers and the weighted mean of their reciprocals. The
bound depends only on the endpoints of an interval containing the
numbers, and the proof uses the secant bound for the reciprocal function.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 7.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 3.
-/

namespace Real

/-- Young's inequality for nonnegative real bases `x` and `y` when the real exponents
satisfy `1 < p` and the reciprocal identity `p⁻¹ + q⁻¹ = 1`. -/
public theorem young_inequality_of_inv_add_inv_eq_one {x y p q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : 1 < p) (hpq : p⁻¹ + q⁻¹ = 1) :
    x * y ≤ x ^ p / p + y ^ q / q :=
  Real.young_inequality_of_nonneg hx hy (Real.holderConjugate_iff.mpr ⟨hp, hpq⟩)

open scoped BigOperators

/-- The secant line through the endpoint values of `μ ↦ 1/μ`
dominates that convex function on the interval `[l, u]`. -/
private theorem one_div_le_endpoint_secant_of_mem_Icc
    {l u μ : ℝ}
    (hLambdaMinPos : 0 < l)
    (hLambdaOrder : l ≤ u)
    (hμ : μ ∈ Set.Icc l u) :
    μ⁻¹ ≤ (u + l - μ) / (u * l) := by
  -- Clear the positive denominator and reduce to the obvious nonnegativity of
  -- `(μ - l) * (u - μ)`.
  have hμPos : 0 < μ := lt_of_lt_of_le hLambdaMinPos hμ.1
  have hLambdaMaxPos : 0 < u := lt_of_lt_of_le hLambdaMinPos hLambdaOrder
  have hProduct := mul_nonneg (sub_nonneg.mpr hμ.1) (sub_nonneg.mpr hμ.2)
  field_simp [hμPos.ne', hLambdaMinPos.ne', hLambdaMaxPos.ne']
  nlinarith

/-- For positive endpoints `l ≤ u`, the product of the weighted means of values
`μ i ∈ [l, u]` and their reciprocals is at most `(u + l)^2 / (4 * u * l)`
when the weights are nonnegative and sum to one. -/
public theorem weighted_kantorovich_inequality
    {ι : Type*} [Fintype ι] {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (μ w : ι → ℝ) (hμ : ∀ i, μ i ∈ Set.Icc l u)
    (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    (∑ i, μ i * w i) * (∑ i, (μ i)⁻¹ * w i) ≤ (u + l)^2 / (4 * u * l) := by
  let a : ℝ := ∑ i, μ i * w i
  let b : ℝ := ∑ i, (μ i)⁻¹ * w i
  have ha : 0 ≤ a := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hl.le.trans (hμ i).1) (hw i)
  have hNumerator :
      ∑ i, (u + l - μ i) * w i =
        u + l - a := by
    -- The weighted secant numerator collapses to the weighted average `a`.
    calc
      ∑ i, (u + l - μ i) * w i =
          ∑ i, ((u + l) * w i -
            μ i * w i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i, (u + l) * w i -
            ∑ i, μ i * w i := by
        rw [Finset.sum_sub_distrib]
      _ = (u + l) * ∑ i, w i -
            ∑ i, μ i * w i := by
        rw [Finset.mul_sum]
      _ = u + l - a := by
        simp [a, hw_sum]
  have hb_le : b ≤ (u + l - a) / (u * l) := by
    -- Sum the scalar secant bounds against the nonnegative weights `w`.
    calc
      b = ∑ i, (μ i)⁻¹ * w i := by
        rfl
      _ ≤ ∑ i,
            ((u + l - μ i) /
              (u * l)) * w i := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (one_div_le_endpoint_secant_of_mem_Icc hl hlu (hμ i)) (hw i)
      _ = (∑ i,
            (u + l - μ i) * w i) /
            (u * l) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = (u + l - a) / (u * l) := by
        rw [hNumerator]
  have hPeak : a * (u + l - a) ≤ (u + l)^2 / 4 := by
    have h := four_mul_le_sq_add a (u + l - a)
    have hsum : a + (u + l - a) = u + l := by ring
    rw [hsum] at h
    linarith
  have hden : 0 ≤ u * l := mul_nonneg (hl.le.trans hlu) hl.le
  change a * b ≤ _
  calc
    a * b ≤ a * ((u + l - a) / (u * l)) := mul_le_mul_of_nonneg_left hb_le ha
    _ = (a * (u + l - a)) / (u * l) := by ring
    _ ≤ ((u + l)^2 / 4) / (u * l) := div_le_div_of_nonneg_right hPeak hden
    _ = (u + l)^2 / (4 * u * l) := by rw [div_div, mul_assoc]

end Real

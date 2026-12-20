/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Complex.Exponential
public import ReasLib.Optimization.Optimality.RelativeAccuracy

/-!
# Relative-scale approximation

A relative-scale approximation to a positive maximum lies between that maximum
and the maximum multiplied by `exp (-δ)` for a positive tolerance `δ`.
Taking reciprocals turns these bounds into multiplicative relative accuracy
with tolerance `exp δ - 1`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 7.
-/

@[expose] public section

/-- A value `phiBar` approximates the positive optimal value `phiStar` in relative scale
at tolerance `δ > 0` when `phiStar * Real.exp (-δ) ≤ phiBar ≤ phiStar`. -/
def IsRelativeScaleDeltaApproximation
    (phiStar δ phiBar : ℝ) : Prop :=
  0 < phiStar ∧ 0 < δ ∧ phiStar ≥ phiBar ∧ phiBar ≥ phiStar * Real.exp (-δ)

namespace IsRelativeScaleDeltaApproximation

/-- A relative-scale approximation has a strictly positive optimal value. -/
theorem optimal_pos {phiStar δ phiBar : ℝ}
    (h : IsRelativeScaleDeltaApproximation phiStar δ phiBar) :
    0 < phiStar :=
  h.1

/-- A relative-scale approximation has a strictly positive tolerance. -/
theorem delta_pos {phiStar δ phiBar : ℝ}
    (h : IsRelativeScaleDeltaApproximation phiStar δ phiBar) :
    0 < δ :=
  h.2.1

/-- The approximate value is at most the optimal value. -/
theorem approx_le {phiStar δ phiBar : ℝ}
    (h : IsRelativeScaleDeltaApproximation phiStar δ phiBar) :
    phiBar ≤ phiStar :=
  h.2.2.1

/-- The optimal value times the exponential of the negated tolerance bounds the
approximate value from below. -/
theorem optimal_mul_exp_neg_le {phiStar δ phiBar : ℝ}
    (h : IsRelativeScaleDeltaApproximation phiStar δ phiBar) :
    phiStar * Real.exp (-δ) ≤ phiBar :=
  h.2.2.2

/-- The exponential lower bound forces the approximate value to be strictly positive. -/
theorem approx_pos {phiStar δ phiBar : ℝ}
    (h : IsRelativeScaleDeltaApproximation phiStar δ phiBar) :
    0 < phiBar := by
  refine lt_of_lt_of_le ?_ h.optimal_mul_exp_neg_le
  exact mul_pos h.optimal_pos (Real.exp_pos _)

/-- Taking reciprocals of the positive optimal and approximate values converts relative-scale
accuracy at tolerance `δ` into multiplicative relative accuracy at tolerance `Real.exp δ - 1`. -/
theorem toIsRelativeAccuracy_inv {phiStar δ phiBar : ℝ}
    (h : IsRelativeScaleDeltaApproximation phiStar δ phiBar) :
    IsRelativeAccuracy (1 / phiStar) (Real.exp δ - 1) (1 / phiBar) := by
  refine ⟨one_div_pos.mpr h.optimal_pos, ?_, ?_⟩
  · exact one_div_le_one_div_of_le h.approx_pos h.approx_le
  · have hrecip : 1 / phiBar ≤ 1 / (phiStar * Real.exp (-δ)) :=
      one_div_le_one_div_of_le (mul_pos h.optimal_pos (Real.exp_pos _))
        h.optimal_mul_exp_neg_le
    calc
      1 / phiBar ≤ 1 / (phiStar * Real.exp (-δ)) := hrecip
      _ = Real.exp δ / phiStar := by
        rw [Real.exp_neg, one_div, mul_inv_rev, inv_inv, div_eq_mul_inv]
      _ = (1 + (Real.exp δ - 1)) * (1 / phiStar) := by
        rw [add_comm (1 : ℝ), sub_add_cancel, div_eq_mul_inv, one_div]

end IsRelativeScaleDeltaApproximation

/-- Relative-scale approximation is equivalent to positivity of the optimal value and tolerance
together with the two-sided exponential bounds on the approximate value. -/
theorem isRelativeScaleDeltaApproximation_iff
    (phiStar δ phiBar : ℝ) :
    IsRelativeScaleDeltaApproximation phiStar δ phiBar ↔
      0 < phiStar ∧ 0 < δ ∧
        phiStar ≥ phiBar ∧ phiBar ≥ phiStar * Real.exp (-δ) :=
  Iff.rfl

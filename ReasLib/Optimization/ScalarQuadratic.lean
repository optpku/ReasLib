/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Scalar quadratic extrema

A nonpositive multiple of a squared displacement is bounded above by its
value at the center. For the real quadratic `a t² / 2 + b t` with `a > 0`,
the minimum on a symmetric closed interval is attained by clipping the
unconstrained minimizer `-b / a` to the interval.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 9.
-/

public section

namespace ReasLib

/-- For a nonnegative coefficient `c`, the value of `-(c * (x - a)^2)` at the
center `a` is zero and bounds its values on any set. -/
theorem isMaxOn_neg_mul_sub_sq {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]
    (s : Set R) (a : R) {c : R} (hc : 0 ≤ c) :
    IsMaxOn (fun x : R => -(c * (x - a) ^ 2)) s a := by
  rw [isMaxOn_iff]
  intro x _
  have hcenter : -(c * (a - a) ^ 2) = 0 := by simp [pow_two]
  rw [hcenter]
  exact neg_nonpos.mpr (mul_nonneg hc (sq_nonneg (x - a)))

/-- A scalar quadratic with positive curvature `a` attains its minimum on
`[-r, r]` at the unconstrained critical point `-b / a` clipped to the interval. -/
theorem scalarQuadratic_le_atClippedPoint {r : ℝ}
    (a b t : ℝ) (ha : 0 < a) (ht : |t| ≤ r) :
    (1 / 2 : ℝ) * a * (max (-r) (min r (-b / a))) ^ 2 +
        b * max (-r) (min r (-b / a)) ≤
      (1 / 2 : ℝ) * a * t ^ 2 + b * t := by
  let c : ℝ := -b / a
  let u : ℝ := max (-r) (min r c)
  have ha0 : a ≠ 0 := ne_of_gt ha
  obtain ⟨ht_lower, ht_upper⟩ := abs_le.mp ht
  have hr : -r ≤ r := ht_lower.trans ht_upper
  have hrewrite (z : ℝ) :
      (1 / 2 : ℝ) * a * z ^ 2 + b * z =
        (a / 2) * (z - c) ^ 2 - b ^ 2 / (2 * a) := by
    -- Complete the square around the unconstrained critical point.
    dsimp [c]
    field_simp [ha0]
    ring
  have hsquare : (u - c) ^ 2 ≤ (t - c) ^ 2 := by
    by_cases hc_low : c ≤ -r
    · have hu : u = -r := by rw [show u = max (-r) (min r c) from rfl,
        min_eq_right (hc_low.trans hr), max_eq_left hc_low]
      rw [hu]
      have hle := sub_le_sub_right ht_lower c
      have hnonneg := sub_nonneg.mpr hc_low
      exact (sq_le_sq₀ hnonneg (hnonneg.trans hle)).2 hle
    · by_cases hc_high : r ≤ c
      · have hu : u = r := by rw [show u = max (-r) (min r c) from rfl,
          min_eq_left hc_high, max_eq_right hr]
        rw [hu, ← neg_sub c r, ← neg_sub c t, neg_sq, neg_sq]
        have hle := sub_le_sub_left ht_upper c
        have hnonneg := sub_nonneg.mpr hc_high
        exact (sq_le_sq₀ hnonneg (hnonneg.trans hle)).2 hle
      · have hu : u = c := by rw [show u = max (-r) (min r c) from rfl,
          min_eq_right (le_of_not_ge hc_high), max_eq_right (le_of_not_ge hc_low)]
        simpa only [hu, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using sq_nonneg (t - c)
  change (1 / 2 : ℝ) * a * u ^ 2 + b * u ≤ (1 / 2 : ℝ) * a * t ^ 2 + b * t
  rw [hrewrite u, hrewrite t]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left hsquare (div_nonneg ha.le zero_le_two)) _

end ReasLib

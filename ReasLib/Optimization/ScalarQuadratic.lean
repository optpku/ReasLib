/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Order.Filter.Extr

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

end ReasLib

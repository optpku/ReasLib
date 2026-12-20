/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang, Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Relative error in normed groups

The relative error of an iterate is its distance from the reference
solution divided by the norm of that solution. It is nonnegative and,
for a nonzero reference solution, vanishes exactly at an exact iterate.
The reverse triangle inequality also bounds the deviation of a norm
ratio from one by the corresponding relative distance.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 9.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 5.
-/

public noncomputable section

universe u

variable {H : Type u} [NormedAddCommGroup H]

/-- The relative iterative solution error at step `v` is the norm of the
difference between the approximate solution `iterates v` and the exact
reference solution `fStar`, divided by the norm of `fStar`. -/
@[expose] def relativeIterateError (iterates : ℕ → H) (fStar : H) (v : ℕ) : ℝ :=
  ‖iterates v - fStar‖ / ‖fStar‖

/-- Relative iterative solution error is the error norm divided by the norm of
the reference solution. -/
@[simp] theorem relativeIterateError_eq (iterates : ℕ → H) (fStar : H) (v : ℕ) :
    relativeIterateError iterates fStar v = ‖iterates v - fStar‖ / ‖fStar‖ := by
  simp [relativeIterateError]

/-- The relative iterative solution error is always nonnegative. -/
theorem relativeIterateError_nonneg (iterates : ℕ → H) (fStar : H) (v : ℕ) :
    0 ≤ relativeIterateError iterates fStar v := by
  rw [relativeIterateError_eq]
  exact div_nonneg (_root_.norm_nonneg _) (_root_.norm_nonneg _)

/-- If the iterate at step `v` equals the exact solution, then the relative
iterative solution error vanishes. -/
@[simp] theorem relativeIterateError_eq_zero_of_eq
    (iterates : ℕ → H) (fStar : H) (v : ℕ)
    (h : iterates v = fStar) :
    relativeIterateError iterates fStar v = 0 := by
  rw [relativeIterateError_eq, h, sub_self, norm_zero, zero_div]

/-- When `fStar ≠ 0`, vanishing relative iterative solution error at step `v`
is equivalent to exact recovery at that step. -/
theorem relativeIterateError_eq_zero_iff
    (iterates : ℕ → H) (fStar : H) (hfStar : fStar ≠ 0) (v : ℕ) :
    relativeIterateError iterates fStar v = 0 ↔ iterates v = fStar := by
  rw [relativeIterateError_eq]
  have hfStar_norm_ne : ‖fStar‖ ≠ 0 := by
    exact norm_ne_zero_iff.mpr hfStar
  constructor
  · intro h
    have hnum : ‖iterates v - fStar‖ = 0 := by
      rcases (div_eq_zero_iff.mp h) with hzero | hzero
      · exact hzero
      · exact (hfStar_norm_ne hzero).elim
    exact sub_eq_zero.mp (norm_eq_zero.mp hnum)
  · intro h
    rw [h, sub_self, norm_zero, zero_div]

/-- For a nonzero vector `u`, the relative distance bound `‖u - v‖ ≤ α * ‖u‖`
forces the norm ratio `‖v‖ / ‖u‖` to differ from one by at most `α`. -/
theorem abs_one_sub_norm_div_norm_le_of_norm_sub_le
    (u v : H) (hu : u ≠ 0) (α : ℝ) (hclose : ‖u - v‖ ≤ α * ‖u‖) :
    |1 - ‖v‖ / ‖u‖| ≤ α := by
  -- Normalize the closeness hypothesis by dividing the standard norm-gap estimate by `‖u‖`.
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hgap : |‖u‖ - ‖v‖| ≤ α * ‖u‖ := (abs_norm_sub_norm_le u v).trans hclose
  have hratio : 1 - ‖v‖ / ‖u‖ = (‖u‖ - ‖v‖) / ‖u‖ := by
    field_simp [hu0.ne']
  have hdiv : |‖u‖ - ‖v‖| / ‖u‖ ≤ α := by
    rw [div_le_iff₀ hu0]
    exact hgap
  calc
    |1 - ‖v‖ / ‖u‖| = |(‖u‖ - ‖v‖) / ‖u‖| := by rw [hratio]
    _ = |‖u‖ - ‖v‖| / ‖u‖ := by rw [abs_div, abs_of_pos hu0]
    _ ≤ α := hdiv

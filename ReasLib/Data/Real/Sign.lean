/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen, Xuanzhi Ren, Yifan Bai
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Sign
import Mathlib.Basic.Sign.Defs

/-!
# The sign of a real number

Multiplying a real number by its sign gives its absolute value, and the
absolute value of the sign is at most one. These identities supply the
coordinatewise sign choice in the support function of the sup-norm unit ball.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 15.
-/

public section

/-- The real-valued sign agrees with the canonical ordered-ring sign. -/
private theorem Real.sign_eq_signType (r : ℝ) : Real.sign r = (SignType.sign r : ℝ) := by
  obtain hr | rfl | hr := lt_trichotomy r 0
  · have hs : SignType.sign r = -1 := _root_.sign_neg hr
    simp [Real.sign_of_neg hr, hs]
  · simp
  · have hs : SignType.sign r = 1 := _root_.sign_pos hr
    simp [Real.sign_of_pos hr, hs]

/-- The sign function satisfies `sign r * r = |r|`. -/
theorem real_sign_mul_self_eq_abs (r : ℝ) : Real.sign r * r = |r| := by
  by_cases hr : r = 0
  · simp [hr]
  · rcases lt_or_gt_of_ne hr with hneg | hpos
    · simp [Real.sign_of_neg hneg, abs_of_neg hneg]
    · simp [Real.sign_of_pos hpos, abs_of_pos hpos]

/-- The absolute value of `Real.sign` is bounded by `1`. -/
theorem Real.abs_sign_le_one (r : ℝ) : |Real.sign r| ≤ (1 : ℝ) := by
  rcases Real.sign_apply_eq r with hneg | hzero | hpos
  · simp [hneg]
  · simp [hzero]
  · simp [hpos]

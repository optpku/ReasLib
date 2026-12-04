module

public import Mathlib.Data.Real.Sign

public section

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

module

public import Mathlib.Analysis.Normed.Group.Basic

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

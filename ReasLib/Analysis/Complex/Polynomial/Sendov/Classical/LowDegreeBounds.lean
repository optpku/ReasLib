/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Moments
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Low-degree bounds for the classical Sendov reduction

In degree seven, explicit coefficient evaluations give a polynomial moment bound.
The resulting numerical estimate is strictly less than one throughout the feasible range.
-/

public section

namespace Sendov.Classical

open MeasureTheory

variable {α : ℝ}

/-- The real degree shift at degree seven is six. -/
lemma M_seven : M 7 = 6 := by norm_num [M]

/-- The squared-radius coefficient at degree seven is `1 - α / 3` for every real `α`. -/
lemma A_seven (α : ℝ) : A 7 α = 1 - α / 3 := by
  rw [A, M]
  push_cast
  ring

/-- At degree seven, `c 7 α` is `1 - α / 6 - α / (2 * (3 + α))` for every real `α`. -/
lemma c_seven (α : ℝ) : c 7 α = 1 - α / 6 - α / (2 * (3 + α)) := by
  rw [c, M]
  push_cast
  ring

/-- For nonnegative `α`, the degree-seven coefficient `c 7 α` is
`(18 - α ^ 2) / (6 * (3 + α))`. -/
lemma c_seven' (hα : 0 ≤ α) : c 7 α = (18 - α ^ 2) / (6 * (3 + α)) := by
  have h3 : (3 : ℝ) + α ≠ 0 := (three_add_pos hα).ne'
  rw [c_seven]
  field_simp
  ring

/-- Under `c 7 α ^ 2 ≤ A 7 α`, the half-integer tangent bound at exponent `1 + 1/2`
bounds the weighted integral on `[0, 1]` by the average of the first two weighted moments
of `Q 7 α`. Exact polynomial integration gives the displayed coefficient expression. -/
lemma integral_seven (hfeas : c 7 α ^ 2 ≤ A 7 α) :
    (∫ t in (0 : ℝ)..1, t ^ 3 * Q 7 α t ^ ((((7 : ℕ) : ℝ) - 4) / 2))
      ≤ 1 / 4 - 3 * c 7 α / 5 + (4 * c 7 α ^ 2 + 3 * A 7 α) / 12
        - 2 * c 7 α * A 7 α / 7 + A 7 α ^ 2 / 16 := by
  have hk : ((((7 : ℕ) : ℝ) - 4) / 2) = ((1 : ℕ) : ℝ) + 1 / 2 := by norm_num
  refine (integral_rpow_le hfeas 1 hk one_pos).trans (le_of_eq ?_)
  have hfun : (fun t : ℝ => t ^ 3 * (Q 7 α t ^ 1 * (Q 7 α t / (2 * 1) + 1 / 2)))
      = fun t : ℝ => 1 * t ^ 3 + (-3 * c 7 α) * t ^ 4
          + ((4 * c 7 α ^ 2 + 3 * A 7 α) / 2) * t ^ 5 + (-2 * c 7 α * A 7 α) * t ^ 6
          + (A 7 α ^ 2 / 2) * t ^ 7 := by
    funext t
    simp only [Q]
    ring
  rw [hfun, integral_poly7]
  ring

/-- For nonnegative `α` with `c 7 α ^ 2 ≤ A 7 α`, the degree-seven bound `R 7 α`
is at most the four elementary terms plus the explicit integral estimate multiplied by
`210 * A 7 α ^ 2 / (4 * (3 + α))`. -/
lemma R_seven_le (hα : 0 ≤ α) (hfeas : c 7 α ^ 2 ≤ A 7 α) :
    R 7 α ≤ 1 / 6 + 1 / (4 * (3 + α)) + 1 / 12 + 1 / (24 * (3 + α))
      + 210 * A 7 α ^ 2 / (4 * (3 + α))
        * (1 / 4 - 3 * c 7 α / 5 + (4 * c 7 α ^ 2 + 3 * A 7 α) / 12
          - 2 * c 7 α * A 7 α / 7 + A 7 α ^ 2 / 16) := by
  have h := R_le_of_integral_le (n := 7) (by norm_num) hα (integral_seven hfeas)
  rw [M_seven] at h
  push_cast at h
  exact h.trans (le_of_eq (by ring))

/-- In degree seven the classical Sendov numerical bound `R 7 α` is strictly less than
one whenever `α` is nonnegative and `c 7 α ^ 2 ≤ A 7 α`. -/
theorem finite_range_seven (hα : 0 ≤ α) (hfeas : c 7 α ^ 2 ≤ A 7 α) : R 7 α < 1 := by
  have h3 : (0 : ℝ) < 3 + α := three_add_pos hα
  have hle : α ≤ 3 := by
    have h := alpha_le_half_M (n := 7) (by norm_num) hfeas
    rw [M_seven] at h
    linarith
  have hR := R_seven_le hα hfeas
  have hid : 1 / 6 + 1 / (4 * (3 + α)) + 1 / 12 + 1 / (24 * (3 + α))
      + 210 * A 7 α ^ 2 / (4 * (3 + α))
        * (1 / 4 - 3 * c 7 α / 5 + (4 * c 7 α ^ 2 + 3 * A 7 α) / 12
          - 2 * c 7 α * A 7 α / 7 + A 7 α ^ 2 / 16)
      = 1 - (-5 * α ^ 6 - 222 * α ^ 5 - 2619 * α ^ 4 + 17388 * α ^ 3 + 19413 * α ^ 2
          - 5022 * α + 33291) / (2592 * (3 + α) ^ 3) := by
    rw [A_seven, c_seven' hα]
    field_simp
    ring
  rw [hid] at hR
  have hP : 0 < -5 * α ^ 6 - 222 * α ^ 5 - 2619 * α ^ 4 + 17388 * α ^ 3 + 19413 * α ^ 2
      - 5022 * α + 33291 := by
    nlinarith [mul_nonneg (pow_nonneg hα 3) (sub_nonneg.2 hle),
      mul_nonneg (pow_nonneg hα 4) (sub_nonneg.2 hle),
      mul_nonneg (pow_nonneg hα 5) (sub_nonneg.2 hle),
      sq_nonneg (19413 * α - 2511)]
  have : 0 < (-5 * α ^ 6 - 222 * α ^ 5 - 2619 * α ^ 4 + 17388 * α ^ 3 + 19413 * α ^ 2
      - 5022 * α + 33291) / (2592 * (3 + α) ^ 3) := div_pos hP (by positivity)
  linarith

end Sendov.Classical

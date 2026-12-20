/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Bounds
public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Moments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The classical Sendov bound in degree five

The square-root tangent at `1/9` bounds the weighted moment in the degree-five reduction.
Feasibility restricts the parameter to the interval on which the resulting bound is strictly below one.
-/

namespace Sendov.Classical

open MeasureTheory

variable {α : ℝ}

/-- The degree shift at degree five is four. -/
private lemma M_five : M 5 = 4 := by norm_num [M]

/-- The quadratic coefficient at degree five is `1 - α / 2` for every real `α`. -/
private lemma A_five (α : ℝ) : A 5 α = 1 - α / 2 := by
  rw [A, M]
  push_cast
  ring

/-- The degree-five coefficient `c 5 α` expands as
`1 - α / 4 - α / (2 * (3 + α))` for every real `α`. -/
private lemma c_five (α : ℝ) : c 5 α = 1 - α / 4 - α / (2 * (3 + α)) := by
  rw [c, M]
  push_cast
  ring

/-- For nonnegative `α`, the degree-five coefficient `c 5 α` has numerator
`12 - α - α ^ 2` over the common denominator `4 * (3 + α)`. -/
private lemma c_five' (hα : 0 ≤ α) : c 5 α = (12 - α - α ^ 2) / (4 * (3 + α)) := by
  have h3 : (3 : ℝ) + α ≠ 0 := (three_add_pos hα).ne'
  rw [c_five]
  field_simp
  ring

/-- Under feasibility, the square-root tangent at `q = 1/9` bounds the degree-five
`t ^ 3`-weighted moment of `√Q` on `[0, 1]`. -/
private lemma integral_five (hfeas : c 5 α ^ 2 ≤ A 5 α) :
    (∫ t in (0 : ℝ)..1, t ^ 3 * Q 5 α t ^ ((((5 : ℕ) : ℝ) - 4) / 2))
      ≤ 3 / 2 * (1 / 4 - 2 * c 5 α / 5 + A 5 α / 6) + 1 / 24 := by
  have hk : ((((5 : ℕ) : ℝ) - 4) / 2) = ((0 : ℕ) : ℝ) + 1 / 2 := by norm_num
  refine (integral_rpow_le hfeas 0 hk (by norm_num : (0:ℝ) < 1/3)).trans (le_of_eq ?_)
  have hfun : (fun t : ℝ =>
      t ^ 3 * (Q 5 α t ^ 0 * (Q 5 α t / (2 * (1/3)) + (1/3) / 2)))
      = fun t : ℝ => (3 / 2 * 1 + 1 / 6) * t ^ 3 + (3 / 2 * (-2 * c 5 α)) * t ^ 4
          + (3 / 2 * A 5 α) * t ^ 5 + 0 * t ^ 6 + 0 * t ^ 7 := by
    funext t
    simp only [Q]
    ring
  rw [hfun, integral_poly7]
  ring

/-- For nonnegative feasible `α`, the square-root tangent at `q = 1/9` gives an upper
bound on `R 5 α` expressed in terms of the degree-five coefficients `c 5 α` and `A 5 α`. -/
private lemma R_five_le (hα : 0 ≤ α) (hfeas : c 5 α ^ 2 ≤ A 5 α) :
    R 5 α ≤ 1 / 6 + 1 / (4 * (3 + α)) + 1 / 8 + 1 / (16 * (3 + α))
      + 60 * A 5 α ^ 2 / (4 * (3 + α))
        * (3 / 2 * (1 / 4 - 2 * c 5 α / 5 + A 5 α / 6) + 1 / 24) := by
  have h := R_le_of_integral_le (n := 5) (by norm_num) hα (integral_five hfeas)
  rw [M_five] at h
  push_cast at h
  exact h.trans (le_of_eq (by ring))

/-- The classical Sendov bound `R 5 α` is strictly less than one for nonnegative `α`
satisfying the feasibility inequality `c 5 α ^ 2 ≤ A 5 α`. -/
public theorem finite_range_five (hα : 0 ≤ α) (hfeas : c 5 α ^ 2 ≤ A 5 α) : R 5 α < 1 := by
  have h3 : (0 : ℝ) < 3 + α := three_add_pos hα
  have hle : α ≤ 2 := by
    have h := alpha_le_half_M (n := 5) (by norm_num) hfeas
    rw [M_five] at h
    linarith
  have hR := R_five_le hα hfeas
  have hid : 1 / 6 + 1 / (4 * (3 + α)) + 1 / 8 + 1 / (16 * (3 + α))
      + 60 * A 5 α ^ 2 / (4 * (3 + α))
        * (3 / 2 * (1 / 4 - 2 * c 5 α / 5 + A 5 α / 6) + 1 / 24)
      = 1 - (-9 * α ^ 4 - 123 * α ^ 3 + 596 * α ^ 2 + 30 * α + 234) / (96 * (3 + α) ^ 2) := by
    rw [A_five, c_five' hα]
    field_simp
    ring
  rw [hid] at hR
  have hP : 0 < -9 * α ^ 4 - 123 * α ^ 3 + 596 * α ^ 2 + 30 * α + 234 := by
    nlinarith [mul_nonneg (pow_nonneg hα 3) (sub_nonneg.2 hle),
      mul_nonneg (pow_nonneg hα 2) (sub_nonneg.2 hle), sq_nonneg α, hα]
  have : 0 < (-9 * α ^ 4 - 123 * α ^ 3 + 596 * α ^ 2 + 30 * α + 234) / (96 * (3 + α) ^ 2) :=
    div_pos hP (by positivity)
  linarith

end Sendov.Classical

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import ReasLib.Analysis.Convex.ExtendedIndicator
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimizing an affine quadratic over a set

A feasible point `p` uniquely minimizes an affine quadratic plus the
extended indicator of `X` if the residual `center - dual - p` satisfies
the supporting inequality `⟪center - dual - p, p - z⟫ ≥ 0` for all
`z ∈ X`. On feasible points the objective gap is the sum of this inner
product and half the squared distance from `p`. Infeasible points have
value `⊤`.
-/

public section

open scoped RealInnerProductSpace

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A supported feasible point is the unique minimizer of its indicator plus
an affine quadratic objective. -/
theorem extendedIndicator_affineQuadratic_uniqueMinimizer {X : Set E} {p center dual : E}
    (hp : p ∈ X)
    (supports : ∀ z ∈ X, 0 ≤ inner ℝ (center - dual - p) (p - z)) :
    (∀ z,
      _root_.extendedIndicator X p +
          ((inner ℝ dual (p - center) + ‖p - center‖ ^ 2 / 2 : ℝ) : EReal) ≤
        _root_.extendedIndicator X z +
          ((inner ℝ dual (z - center) + ‖z - center‖ ^ 2 / 2 : ℝ) : EReal)) ∧
      (∀ z,
        _root_.extendedIndicator X z +
            ((inner ℝ dual (z - center) + ‖z - center‖ ^ 2 / 2 : ℝ) : EReal) ≤
          _root_.extendedIndicator X p +
            ((inner ℝ dual (p - center) + ‖p - center‖ ^ 2 / 2 : ℝ) : EReal) →
        z = p) ∧
      _root_.extendedIndicator X p ≠ ⊤ := by
  -- Completing the square records the objective gap as the support term plus
  -- half the squared distance from the candidate.
  have objective_gap (z : E) :
      inner ℝ dual (z - center) + ‖z - center‖ ^ 2 / 2 =
        inner ℝ dual (p - center) + ‖p - center‖ ^ 2 / 2 +
          inner ℝ (center - dual - p) (p - z) + ‖z - p‖ ^ 2 / 2 := by
    have displacement : z - center = (p - center) + (z - p) := by
      abel
    rw [displacement, norm_add_sq_real]
    simp only [inner_add_right, inner_sub_left, inner_sub_right]
    ring
  constructor
  · intro z
    by_cases hz : z ∈ X
    · rw [_root_.extendedIndicator_of_mem hp, _root_.extendedIndicator_of_mem hz]
      simp only [zero_add, EReal.coe_le_coe_iff]
      rw [objective_gap z]
      nlinarith [supports z hz, sq_nonneg ‖z - p‖]
    · rw [_root_.extendedIndicator_of_mem hp, _root_.extendedIndicator_of_not_mem hz]
      rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  constructor
  · intro z objective_le
    by_cases hz : z ∈ X
    · have real_objective_le :
          inner ℝ dual (z - center) + ‖z - center‖ ^ 2 / 2 ≤
            inner ℝ dual (p - center) + ‖p - center‖ ^ 2 / 2 := by
        simpa only [_root_.extendedIndicator_of_mem hz, _root_.extendedIndicator_of_mem hp,
          zero_add, EReal.coe_le_coe_iff] using objective_le
      have distance_zero : ‖z - p‖ = 0 := by
        rw [objective_gap z] at real_objective_le
        by_contra distance_ne
        nlinarith [supports z hz, sq_pos_of_ne_zero distance_ne]
      exact sub_eq_zero.mp (norm_eq_zero.mp distance_zero)
    · have top_le : ⊤ ≤
          _root_.extendedIndicator X p +
            ((inner ℝ dual (p - center) + ‖p - center‖ ^ 2 / 2 : ℝ) : EReal) := by
        rw [_root_.extendedIndicator_of_not_mem hz,
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at objective_le
        exact objective_le
      have finite_ne_top :
          _root_.extendedIndicator X p +
              ((inner ℝ dual (p - center) + ‖p - center‖ ^ 2 / 2 : ℝ) : EReal) ≠ ⊤ := by
        rw [_root_.extendedIndicator_of_mem hp, zero_add]
        exact EReal.coe_ne_top _
      exact (finite_ne_top (top_unique top_le)).elim
  · rw [_root_.extendedIndicator_of_mem hp]
    exact EReal.coe_ne_top 0

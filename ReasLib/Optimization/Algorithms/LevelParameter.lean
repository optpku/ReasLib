/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing the level-method parameter

The iteration bound contains the denominator factor `α (1 - α)² (2 - α)`,
which is positive for `0 < α < 1`. Completing the square in `(1 - α)²`
shows that the factor is at most `1 / 4`. The admissible choice
`α = 1 / (2 + √2)` attains that maximum.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization* (2004), Chapter 3.
-/

@[expose] public section

noncomputable section

open Set Real

/-- The level-method iteration-cap factor at coefficient `α` is
`α (1 - α)^2 (2 - α)`, equivalently `(1 - α)^2 (1 - (1 - α)^2)`. -/
def levelParameterObjective (α : ℝ) : ℝ :=
  α * (1 - α) ^ 2 * (2 - α)

/-- The optimal level parameter `α* = 1 / (2 + √2)`. -/
def optimalLevelParameter : ℝ :=
  1 / (2 + sqrt 2)

/-- The complement of the optimal level parameter is `1 - α* = √2 / 2`. -/
theorem one_sub_optimalLevelParameter_eq :
    1 - optimalLevelParameter = sqrt 2 / 2 := by
  rw [optimalLevelParameter]
  field_simp [show (2 + sqrt 2 : ℝ) ≠ 0 by positivity]
  ring_nf
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- For every real coefficient, the level-parameter objective is one quarter minus the square
of the difference between the squared complementary coefficient and one half. -/
theorem levelParameterObjective_eq_quarter_sub_sq (α : ℝ) :
    levelParameterObjective α =
      1 / 4 - ((1 - α) ^ 2 - 1 / 2) ^ 2 := by
  unfold levelParameterObjective
  ring

/-- On the admissible interval `(0, 1)`, the level-parameter objective is strictly positive. -/
theorem levelParameterObjective_pos {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    0 < levelParameterObjective α := by
  rcases hα with ⟨hα0, hα1⟩
  have hOneSub : 0 < 1 - α := sub_pos.mpr hα1
  have hTwoSub : 0 < 2 - α := by linarith
  rw [levelParameterObjective]
  exact mul_pos (mul_pos hα0 (pow_pos hOneSub 2)) hTwoSub

private theorem optimalLevelParameter_sq :
    (1 - optimalLevelParameter) ^ 2 = 1 / 2 := by
  rw [one_sub_optimalLevelParameter_eq]
  ring_nf
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Evaluating the level-parameter objective at the displayed optimizer gives the extremal value
`1 / 4`. -/
theorem optimalLevelParameterObjective_eq_quarter :
    levelParameterObjective optimalLevelParameter = 1 / 4 := by
  rw [levelParameterObjective_eq_quarter_sub_sq, optimalLevelParameter_sq]
  ring

/-- The displayed optimizer lies in the admissible interval `(0, 1)`. -/
theorem optimalLevelParameter_mem_Ioo :
    optimalLevelParameter ∈ Ioo (0 : ℝ) 1 := by
  have hsqrt2 : 0 < sqrt 2 := by
    exact sqrt_pos.2 (by norm_num)
  have hsqrt2_lt_two : sqrt 2 < 2 := by
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), hsqrt2]
  rw [mem_Ioo]
  constructor
  · nlinarith [one_sub_optimalLevelParameter_eq, hsqrt2_lt_two]
  · nlinarith [one_sub_optimalLevelParameter_eq, hsqrt2]

/-- The displayed optimizer lies in the feasible interval `[0, 1]`. -/
theorem optimalLevelParameter_mem_Icc :
    optimalLevelParameter ∈ Icc (0 : ℝ) 1 := by
  rcases optimalLevelParameter_mem_Ioo with ⟨h0, h1⟩
  exact ⟨le_of_lt h0, le_of_lt h1⟩

/-- The displayed optimizer maximizes the level-parameter objective on `[0, 1]`. -/
theorem optimalLevelParameter_isMaxOn :
    IsMaxOn levelParameterObjective (Icc (0 : ℝ) 1) optimalLevelParameter := by
  rw [isMaxOn_iff]
  intro α _
  rw [levelParameterObjective_eq_quarter_sub_sq, optimalLevelParameterObjective_eq_quarter]
  nlinarith [sq_nonneg ((1 - α) ^ 2 - 1 / 2)]

end

end

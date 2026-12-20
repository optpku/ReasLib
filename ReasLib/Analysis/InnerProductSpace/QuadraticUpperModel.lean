/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2023 Chenyi Li, Ziyu Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang, Yuxuan Wu, Junda Ying,
         Hongjia Chen, Shengyang Xu, Zaiwen Wen
-/
module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Tactic

/-! # A value gap bound from a global quadratic upper model -/
public section
open Set

/-- A quadratic upper model controls its vector field by the value gap to a global minimum.
The vector field need not be a gradient and the objective need not be convex. -/
theorem inv_two_mul_norm_sq_le_sub_of_quadratic_upper_model
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} {L : ℝ} {xm : E} (hL : 0 < L)
    (hupper : ∀ x y : E,
      f y ≤ f x + inner ℝ (g x) (y - x) + L / 2 * ‖y - x‖ ^ 2)
    (hmin : IsMinOn f univ xm) (x : E) :
    1 / (2 * L) * ‖g x‖ ^ 2 ≤ f x - f xm := by
  let y := x - (1 / L) • g x
  have he : f x + inner ℝ (g x) (y - x) + L / 2 * ‖y - x‖ ^ 2 =
      f x - 1 / (2 * L) * ‖g x‖ ^ 2 := by
    simp only [y, sub_sub_cancel_left, inner_neg_right, inner_smul_right,
      real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (one_div_pos.mpr hL)]
    field_simp
    ring
  have h := (hmin (mem_univ y)).trans (hupper x y)
  rw [he] at h
  linarith

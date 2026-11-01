/-
Copyright (c) 2023 Chenyi Li, Ziyu Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang, Yuxuan Wu, Junda Ying,
         Hongjia Chen, Shengyang Xu, Zaiwen Wen
-/
module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.Uniform

/-! # Lipschitz control from a cocoercive pairing -/
public section
open Set

/-- A cocoercive map is Lipschitz on its domain. No completeness or convexity is needed. -/
theorem lipschitzOnWith_of_inv_mul_norm_sub_sq_le_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : E → E} {s : Set E} {L : NNReal} (hL : 0 < L)
    (hg : ∀ x ∈ s, ∀ y ∈ s,
      1 / (L : ℝ) * ‖g x - g y‖ ^ 2 ≤ inner ℝ (g x - g y) (x - y)) :
    LipschitzOnWith L g s := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x hx y hy
  have hL' : (0 : ℝ) < L := hL
  have hp : ‖g x - g y‖ ^ 2 ≤ (L : ℝ) * (‖g x - g y‖ * ‖x - y‖) := by
    have h := (hg x hx y hy).trans (real_inner_le_norm _ _)
    have hd : ‖g x - g y‖ ^ 2 / (L : ℝ) ≤ ‖g x - g y‖ * ‖x - y‖ := by
      simpa only [one_div, div_eq_mul_inv, one_mul, mul_one, mul_comm] using h
    simpa only [mul_comm] using (div_le_iff₀ hL').mp hd
  by_cases hz : ‖g x - g y‖ = 0
  · rw [hz]
    positivity
  · have hn : 0 < ‖g x - g y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    exact (mul_le_mul_iff_right₀ hn).mp (by nlinarith [hp])

/-
Copyright (c) 2023 Chenyi Li, Ziyu Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang, Yuxuan Wu, Junda Ying,
         Hongjia Chen, Shengyang Xu, Zaiwen Wen
-/
module
public import ReasLib.Analysis.Convex.FirstOrder
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Quadratic shift convexity and first-order upper models -/
public section
open Set InnerProductSpace

/-- Convexity of the quadratic minus the objective is exactly its first-order upper model.
The constant is any real number and completeness is unnecessary. -/
theorem convexOn_quadratic_sub_iff_fderiv_upper_model
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {s : Set E} {L : ℝ}
    (hs : Convex ℝ s) (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) :
    ConvexOn ℝ s (fun x ↦ L / 2 * ‖x‖ ^ 2 - f x) ↔
      ∀ x ∈ s, ∀ y ∈ s,
        f y ≤ f x + fderiv ℝ f x (y - x) + L / 2 * ‖y - x‖ ^ 2 := by
  have hd (x : E) (hx : x ∈ s) :
      HasFDerivAt (fun x ↦ L / 2 * ‖x‖ ^ 2 - f x)
        ((L / 2) • (2 • innerSL ℝ x) - fderiv ℝ f x) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (L / 2)).sub (hf x hx).hasFDerivAt
  rw [convexOn_iff_forall_fderiv_support hs hd]
  apply forall₂_congr
  intro x hx
  apply forall₂_congr
  intro y hy
  have hn := norm_sub_sq_real y x
  have hi : inner ℝ x (y - x) = inner ℝ y x - ‖x‖ ^ 2 := by
    rw [inner_sub_right, real_inner_comm x y, real_inner_self_eq_norm_sq]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, innerSL_apply_apply, two_smul]
  rw [hn, hi]
  constructor <;> intro h <;> nlinarith

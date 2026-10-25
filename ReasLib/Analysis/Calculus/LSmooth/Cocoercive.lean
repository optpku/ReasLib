/-
Copyright (c) 2023 Chenyi Li, Ziyu Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang, Yuxuan Wu, Junda Ying,
         Hongjia Chen, Shengyang Xu, Zaiwen Wen
-/
module
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
public import ReasLib.Analysis.InnerProductSpace.Cocoercive
public import ReasLib.Analysis.InnerProductSpace.QuadraticUpperModel
public import ReasLib.Analysis.Convex.QuadraticUpperModel

/-! # Smoothness, quadratic shifts and cocoercivity on a Hilbert space -/
public section
noncomputable section
open Set InnerProductSpace

/-- For a differentiable convex function on the whole space, a convex quadratic shift
is equivalent to cocoercivity of its gradient. -/
theorem convexOn_quadratic_sub_iff_gradient_cocoercive
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {L : ℝ} (hf : Differentiable ℝ f)
    (hc : ConvexOn ℝ univ f) (hL : 0 < L) :
    ConvexOn ℝ univ (fun x ↦ L / 2 * ‖x‖ ^ 2 - f x) ↔
      ∀ x y : E, 1 / L * ‖gradient f x - gradient f y‖ ^ 2 ≤
        inner ℝ (gradient f x - gradient f y) (x - y) := by
  constructor
  · intro hshift
    have hu := (convexOn_quadratic_sub_iff_fderiv_upper_model convex_univ
      (fun x _ ↦ hf x)).mp hshift
    have hgap (a b : E) : 1 / (2 * L) * ‖gradient f b - gradient f a‖ ^ 2 ≤
        f b - f a - inner ℝ (gradient f a) (b - a) := by
      let F := fun z : E ↦ f z - inner ℝ (gradient f a) z
      let G := fun z : E ↦ gradient f z - gradient f a
      have hmodel (z w : E) :
          F w ≤ F z + inner ℝ (G z) (w - z) + L / 2 * ‖w - z‖ ^ 2 := by
        have h := hu z (mem_univ z) w (mem_univ w)
        rw [(hf z).hasGradientAt.hasFDerivAt.fderiv] at h
        simp only [toDual_apply_apply] at h
        dsimp [F, G]
        simp only [inner_sub_left, inner_sub_right]
        simp only [inner_sub_right] at h
        linarith
      have hmin : IsMinOn F univ a := by
        intro z _
        have h := hc.firstOrder_of_hasFDerivAt (hf a).hasGradientAt.hasFDerivAt
          (mem_univ a) (mem_univ z)
        simp only [toDual_apply_apply, inner_sub_right] at h
        dsimp [F]
        linarith
      have h := inv_two_mul_norm_sq_le_sub_of_quadratic_upper_model hL hmodel hmin b
      dsimp [F, G] at h
      rw [inner_sub_right]
      linarith
    intro x y
    have hxy := hgap x y
    have hyx := hgap y x
    rw [norm_sub_rev] at hxy
    have hneg : inner ℝ (gradient f x) (y - x) =
        -inner ℝ (gradient f x) (x - y) := by rw [← neg_sub x y, inner_neg_right]
    calc
      _ = 1 / (2 * L) * ‖gradient f x - gradient f y‖ ^ 2 +
          1 / (2 * L) * ‖gradient f x - gradient f y‖ ^ 2 := by ring
      _ ≤ (f y - f x - inner ℝ (gradient f x) (y - x)) +
          (f x - f y - inner ℝ (gradient f y) (x - y)) := add_le_add hxy hyx
      _ = _ := by rw [hneg, inner_sub_left]; ring
  · intro hco
    let Lc : NNReal := ⟨L, hL.le⟩
    have hpos : 0 < Lc := hL
    have hlip : LipschitzOnWith Lc (gradient f) univ :=
      lipschitzOnWith_of_inv_mul_norm_sub_sq_le_inner hpos (fun x _ y _ ↦ hco x y)
    have hsmooth : is_l_smooth_on f univ Lc :=
      is_l_smooth_on_iff_lipschitzOnWith_gradient.mpr ⟨fun x _ ↦ hf x, hlip⟩
    apply (convexOn_quadratic_sub_iff_fderiv_upper_model convex_univ (fun x _ ↦ hf x)).mpr
    intro x _ y _
    exact hsmooth.upper_bound convex_univ (mem_univ x) (mem_univ y)

/-- A convex function is smooth exactly when it is differentiable and its gradient is cocoercive.
Differentiability remains explicit because the canonical gradient otherwise defaults to zero. -/
theorem is_l_smooth_on_univ_iff_gradient_cocoercive
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {L : NNReal} (hc : ConvexOn ℝ univ f) (hL : 0 < L) :
    is_l_smooth_on f univ L ↔ Differentiable ℝ f ∧
      ∀ x y : E, 1 / (L : ℝ) * ‖gradient f x - gradient f y‖ ^ 2 ≤
        inner ℝ (gradient f x - gradient f y) (x - y) := by
  constructor
  · intro hsmooth
    have hd : Differentiable ℝ f := fun x ↦ hsmooth.1 x (mem_univ x)
    refine ⟨hd, (convexOn_quadratic_sub_iff_gradient_cocoercive hd hc hL).mp ?_⟩
    apply (convexOn_quadratic_sub_iff_fderiv_upper_model convex_univ
      (fun x _ ↦ hd x)).mpr
    intro x _ y _
    exact hsmooth.upper_bound convex_univ (mem_univ x) (mem_univ y)
  · rintro ⟨hd, hco⟩
    apply is_l_smooth_on_iff_lipschitzOnWith_gradient.mpr
    exact ⟨fun x _ ↦ hd x,
      lipschitzOnWith_of_inv_mul_norm_sub_sq_le_inner hL (fun x _ y _ ↦ hco x y)⟩

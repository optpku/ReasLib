/-
Copyright (c) 2023 Chenyi Li, Ziyu Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang, Yuxuan Wu, Junda Ying,
         Hongjia Chen, Shengyang Xu, Zaiwen Wen
-/
module
public import ReasLib.Analysis.Calculus.LSmooth
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Quadratic upper bounds for smooth functions on convex domains -/
public section
open Set

/-- Lipschitz control of the derivative gives a quadratic upper model along each segment.
The objective need not be convex; the constant may be zero. -/
theorem is_l_smooth_on.upper_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : Set E} {L : NNReal}
    (hf : is_l_smooth_on f s L) (hs : Convex ℝ s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    f y ≤ f x + fderiv ℝ f x (y - x) + (L : ℝ) / 2 * ‖y - x‖ ^ 2 := by
  let l : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  let g := f ∘ l
  let g' := fun t ↦ fderiv ℝ f (l t) (y - x)
  let K : ℝ := L * ‖y - x‖ ^ 2
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g (g' t) t :=
    ((hf.1 _ (hs.lineMap_mem hx hy ht)).hasFDerivAt).comp_hasDerivAt t
      AffineMap.hasDerivAt_lineMap
  have hg' (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : g' t ≤ g' 0 + K * t := by
    have hbound := (lipschitzOnWith_iff_norm_sub_le.mp hf.2)
      (hs.lineMap_mem hx hy ⟨ht.1, ht.2.le⟩) hx
    have hnorm : ‖g' t - g' 0‖ ≤ K * t := by
      calc
        _ = ‖(fderiv ℝ f (l t) - fderiv ℝ f x) (y - x)‖ := by simp [g', l]
        _ ≤ ‖fderiv ℝ f (l t) - fderiv ℝ f x‖ * ‖y - x‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((L : ℝ) * ‖l t - x‖) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
        _ = K * t := by
          simp only [l, AffineMap.lineMap_apply_module', add_sub_cancel_right,
            norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, K]
          ring
    have hle := (le_abs_self (g' t - g' 0)).trans hnorm
    linarith
  let B := fun t : ℝ ↦ g 0 + t * g' 0 + t ^ 2 * (K / 2)
  have hB (t : ℝ) : HasDerivAt B (g' 0 + K * t) t := by
    convert! (((hasDerivAt_id t).mul_const (g' 0)).const_add (g 0)).add
      (((hasDerivAt_id t).pow 2).mul_const (K / 2)) using 1
    simp only [id_eq] <;> ring
  have he : g 1 ≤ B 1 := image_le_of_deriv_right_le_deriv_boundary
    (HasDerivAt.continuousOn hd)
    (fun t ht ↦ (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (by simp [B]) (HasDerivAt.continuousOn (fun t _ ↦ hB t))
    (fun t _ ↦ (hB t).hasDerivWithinAt) hg' (by norm_num)
  simpa [g, B, g', K, l, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using he

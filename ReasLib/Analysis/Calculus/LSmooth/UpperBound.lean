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

section

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a convex subset `D` of a real normed space, `L`-smoothness gives a quadratic
upper model between any two points of `D`, with the Fréchet derivative as its linear term. -/
theorem is_l_smooth_on_fderiv_descent {L : NNReal} {D : Set E} {f : E → ℝ}
    (hD : Convex ℝ D) (hf : is_l_smooth_on f D L)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    f y ≤
      f x + fderiv ℝ f x (y - x) + ((L : ℝ) / 2) * ‖y - x‖ ^ (2 : ℕ) :=
  hf.upper_bound hD hx hy

/-- On the whole space, `L`-smoothness gives an unrestricted quadratic upper model
with the Fréchet derivative as its linear term. -/
theorem is_l_smooth_on_univ_fderiv_descent {L : NNReal} {f : E → ℝ}
    (hf : is_l_smooth_on f Set.univ L) (x y : E) :
    f y ≤
      f x + fderiv ℝ f x (y - x) + ((L : ℝ) / 2) * ‖y - x‖ ^ (2 : ℕ) :=
  hf.upper_bound convex_univ (by simp) (by simp)

end

section

universe u

open scoped Gradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If `D` is convex and `f` is `L`-smooth on `D` in a real Hilbert space, then
`f y ≤ f x + ⟪∇ f x, y - x⟫ + (L / 2) * ‖x - y‖²` for all `x, y ∈ D`.
The gradient is the ambient gradient, using differentiability at each point of `D`. -/
theorem is_l_smooth_on_descent_lemma {L : NNReal} {D : Set E} {f : E → ℝ}
    (hD : Convex ℝ D) (hf : is_l_smooth_on f D L)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    f y ≤
      f x + inner ℝ (∇ f x) (y - x) + ((L : ℝ) / 2) * ‖x - y‖ ^ (2 : ℕ) := by
  have hx_diff : DifferentiableAt ℝ f x := hf.1 x hx
  have h := hf.upper_bound hD hx hy
  rw [HasGradientAt.fderiv_apply hx_diff.hasGradientAt, norm_sub_rev] at h
  exact h

/-- On the whole real Hilbert space, `L`-smoothness gives a quadratic upper model
with the ambient gradient field as its linear term. -/
theorem is_l_smooth_on_univ_descent_lemma {L : NNReal} {f : E → ℝ}
    (hf : is_l_smooth_on f Set.univ L) (x y : E) :
    f y ≤
      f x + inner ℝ (∇ f x) (y - x) + ((L : ℝ) / 2) * ‖x - y‖ ^ (2 : ℕ) := by
  simpa using is_l_smooth_on_descent_lemma convex_univ hf (by simp) (by simp)

end

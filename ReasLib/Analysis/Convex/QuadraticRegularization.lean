/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.AffineModel
public import Mathlib.Analysis.Convex.Strong
import ReasLib.Analysis.InnerProductSpace.Quadratic
import Mathlib.Tactic.FieldSimp

/-! # Centered quadratic regularization -/

@[expose] public section

noncomputable section

universe u

section Objective

variable {E : Type u} [NormedAddCommGroup E]

/-- The quadratic regularization of `f` centered at `x0` with parameter `δ`. -/
def quadraticallyRegularizedObjective (f : E → ℝ) (δ : ℝ) (x0 : E) : E → ℝ :=
  fun x ↦ f x + (δ / 2) * ‖x - x0‖ ^ (2 : ℕ)

/-- Evaluating the quadratic regularization recovers the centered squared-distance penalty. -/
@[simp] theorem quadraticallyRegularizedObjective_apply (f : E → ℝ) (δ : ℝ) (x0 x : E) :
    quadraticallyRegularizedObjective f δ x0 x =
      f x + (δ / 2) * ‖x - x0‖ ^ (2 : ℕ) :=
  rfl

end Objective

section ObjectiveStrongConvexity

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem strongConvexOn_origin_quadraticPenalty (δ : ℝ) :
    StrongConvexOn Set.univ δ (fun x : E ↦ (δ / 2) * ‖x‖ ^ (2 : ℕ)) := by
  rw [strongConvexOn_iff_convex]
  simpa using convexOn_const (0 : ℝ) convex_univ

private theorem strongConvexOn_translate_sub
    {δ : ℝ} {f : E → ℝ} (hf : StrongConvexOn Set.univ δ f) (x0 : E) :
    StrongConvexOn Set.univ δ (fun x ↦ f (x - x0)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let u := x - x0
  let v := y - x0
  have h :
      f (a • u + b • v) ≤
        a * f u + b * f v - a * b * ((δ / 2) * ‖u - v‖ ^ (2 : ℕ)) :=
    hf.2 (by simp [u]) (by simp [v]) ha hb hab
  have hcomb : a • u + b • v = (a • x + b • y) - x0 := by
    dsimp [u, v]
    calc
      a • (x - x0) + b • (y - x0)
          = a • x + a • (-x0) + (b • y + b • (-x0)) := by
              simp [sub_eq_add_neg, smul_add]
      _ = a • x + b • y + (a • (-x0) + b • (-x0)) := by
            abel_nf
      _ = a • x + b • y + (a + b) • (-x0) := by
            rw [← add_smul]
      _ = a • x + b • y + -x0 := by
            simp [hab]
      _ = (a • x + b • y) - x0 := by
            simp [sub_eq_add_neg]
  have huv : u - v = x - y := by
    dsimp [u, v]
    abel_nf
  rw [hcomb, huv] at h
  simpa [u, v, sub_eq_add_neg, hab, add_assoc, add_left_comm, add_comm] using h

/-- The centered quadratic regularization with zero base objective is `δ`-strongly convex on the
whole space. -/
theorem quadraticallyRegularizedObjective_zero_strongConvexOn (x0 : E) (δ : ℝ) :
    StrongConvexOn Set.univ δ (quadraticallyRegularizedObjective (fun _ : E ↦ 0) δ x0) := by
  have hq :
      quadraticallyRegularizedObjective (fun _ : E ↦ 0) δ x0 =
        fun x : E ↦ (δ / 2) * ‖x - x0‖ ^ (2 : ℕ) := by
    funext x
    simp [quadraticallyRegularizedObjective_apply]
  exact hq.symm ▸
    strongConvexOn_translate_sub (strongConvexOn_origin_quadraticPenalty δ) x0

end ObjectiveStrongConvexity

namespace ReasLib.Analysis.Convex

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For nonzero `γ`, the quadratically regularized affine model at `xBar` is a constant plus
`γ / 2` times the squared distance to `xBar - γ⁻¹ • g xBar`. -/
theorem affineModelAt_regularized_eq_completedSquare
    (f : E → ℝ) (g : E → E) (xBar x : E) {γ : ℝ} (hγ : γ ≠ 0) :
    quadraticallyRegularizedObjective (affineModelAt f g xBar) γ xBar x =
      f xBar + (γ / 2) * ‖x - (xBar - γ⁻¹ • g xBar)‖ ^ (2 : ℕ) -
        (1 / (2 * γ)) * ‖g xBar‖ ^ (2 : ℕ) := by
  rw [quadraticallyRegularizedObjective_apply, affineModelAt_apply,
    forward_shift_norm_sq_expansion xBar x (g xBar) γ⁻¹, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  field_simp [hγ]
  ring

end ReasLib.Analysis.Convex

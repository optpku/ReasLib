/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Group.Uniform

@[expose] public section

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real-valued function is `L`-smooth on `D` when it is differentiable at every
point of `D` and its Fréchet derivative is `L`-Lipschitz on `D`. -/
def is_l_smooth_on (f : E → ℝ) (D : Set E) (L : NNReal) : Prop :=
  (∀ x ∈ D, DifferentiableAt ℝ f x) ∧ LipschitzOnWith L (fderiv ℝ f) D

/-- An `L`-smooth function on `D` is equivalently differentiable at every point of `D` and
satisfies the operator-norm estimate `‖f'(x) - f'(y)‖ ≤ L ‖x - y‖` for all `x, y ∈ D`. -/
theorem is_l_smooth_on_iff {f : E → ℝ} {D : Set E} {L : NNReal} :
    is_l_smooth_on f D L ↔
      (∀ x ∈ D, DifferentiableAt ℝ f x) ∧
        ∀ x ∈ D, ∀ y ∈ D, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ (L : ℝ) * ‖x - y‖ := by
  rw [is_l_smooth_on, lipschitzOnWith_iff_norm_sub_le]

end

section

open scoped Gradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- In a real Hilbert space, `is_l_smooth_on` is equivalently differentiability on `D` together
with `L`-Lipschitz control of the canonical gradient field on `D`. -/
theorem is_l_smooth_on_iff_lipschitzOnWith_gradient {f : E → ℝ} {D : Set E} {L : NNReal} :
    is_l_smooth_on f D L ↔
      (∀ x ∈ D, DifferentiableAt ℝ f x) ∧ LipschitzOnWith L (∇ f) D := by
  rw [is_l_smooth_on]
  constructor
  · rintro ⟨hdiff, hderiv⟩
    refine ⟨hdiff, ?_⟩
    rw [lipschitzOnWith_iff_norm_sub_le] at hderiv ⊢
    intro x hx y hy
    have hx' := hdiff x hx
    have hy' := hdiff y hy
    have hxy : ‖InnerProductSpace.toDual ℝ E (∇ f x - ∇ f y)‖ ≤ (L : ℝ) * ‖x - y‖ := by
      simpa [hx'.hasGradientAt.hasFDerivAt.fderiv, hy'.hasGradientAt.hasFDerivAt.fderiv, map_sub]
        using hderiv hx hy
    rwa [(InnerProductSpace.toDual ℝ E).norm_map] at hxy
  · rintro ⟨hdiff, hgrad⟩
    refine ⟨hdiff, ?_⟩
    rw [lipschitzOnWith_iff_norm_sub_le] at hgrad ⊢
    intro x hx y hy
    have hx' := hdiff x hx
    have hy' := hdiff y hy
    have hxy : ‖InnerProductSpace.toDual ℝ E (∇ f x - ∇ f y)‖ ≤ (L : ℝ) * ‖x - y‖ := by
      rw [(InnerProductSpace.toDual ℝ E).norm_map]
      exact hgrad hx hy
    simpa [hx'.hasGradientAt.hasFDerivAt.fderiv, hy'.hasGradientAt.hasFDerivAt.fderiv, map_sub]
      using hxy

/-- In a real Hilbert space, `is_l_smooth_on` is equivalently differentiability on `D` together
with the norm difference estimate for the gradient field. -/
theorem is_l_smooth_on_iff_forall_norm_sub_le {f : E → ℝ} {D : Set E} {L : NNReal} :
    is_l_smooth_on f D L ↔
      (∀ x ∈ D, DifferentiableAt ℝ f x) ∧
        ∀ x ∈ D, ∀ y ∈ D,
          ‖∇ f x - ∇ f y‖ ≤ (L : ℝ) * ‖x - y‖ := by
  rw [is_l_smooth_on_iff_lipschitzOnWith_gradient, lipschitzOnWith_iff_norm_sub_le]

end

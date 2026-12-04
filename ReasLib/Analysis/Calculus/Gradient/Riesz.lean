/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Riesz representation of gradients

Within a set on which the derivative is unique at the point in question,
`gradientWithin` is the unique vector representing the Fréchet derivative by
the real inner product. The predicate `HasGradientVectorAt` records an
explicit representing vector on any real inner product space and agrees
with `HasGradientAt` on complete spaces.
-/

public section

open InnerProductSpace
open scoped InnerProductSpace

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If `f` is differentiable at `x` within `C` and `C` has a unique derivative at `x`,
then the Fréchet derivative within `C` in direction `y` is the real inner product of `y`
with the canonical vector `gradientWithin f C x`. -/
theorem DifferentiableWithinAt.fderivWithin_apply_eq_inner_gradientWithin
    {C : Set H} {f : H → ℝ} {x y : H}
    (hf : DifferentiableWithinAt ℝ f C x) (hC : UniqueDiffWithinAt ℝ C x) :
    fderivWithin ℝ f C x y = ⟪y, gradientWithin f C x⟫_ℝ :=
  hf.hasGradientWithinAt.fderivWithin_apply hC |>.trans (real_inner_comm y (gradientWithin f C x))

/-- If `f` is differentiable at `x` within `C` and `C` has a unique derivative at `x`,
then `gradientWithin f C x` is the unique Riesz representer of the Fréchet derivative within
`C` in every direction. -/
theorem DifferentiableWithinAt.existsUnique_inner_fderivWithin
    {C : Set H} {f : H → ℝ} {x : H}
    (hf : DifferentiableWithinAt ℝ f C x) (hC : UniqueDiffWithinAt ℝ C x) :
    ∃! g : H, ∀ y : H, fderivWithin ℝ f C x y = ⟪y, g⟫_ℝ := by
  have hgradient : ∀ y : H, fderivWithin ℝ f C x y = ⟪y, gradientWithin f C x⟫_ℝ :=
    fun y ↦ hf.fderivWithin_apply_eq_inner_gradientWithin hC
  refine ⟨gradientWithin f C x, hgradient, ?_⟩
  intro g hg
  exact ext_inner_left ℝ fun y ↦ (hg y).symm.trans (hgradient y)

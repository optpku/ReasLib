/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Analysis.Convex.FirstOrder
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # First-order convexity via within-set gradients -/

public section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace ConvexOn

variable {Q : Set E} {f : E → ℝ}

/-- A convex function lies above every feasible tangent plane arising from an explicit within-set
gradient witness at the base point. -/
theorem lower_tangent_plane_of_hasGradientWithinAt
    (hf_conv : ConvexOn ℝ Q f)
    (x : E) (hx : x ∈ Q) (g : E) (hgrad : HasGradientWithinAt f g Q x) (y : E) (hy : y ∈ Q) :
    f y ≥ f x + inner ℝ g (y - x) := by
  simpa only [ge_iff_le, InnerProductSpace.toDual_apply_apply] using
    hf_conv.firstOrder_of_hasFDerivWithinAt hgrad.hasFDerivWithinAt hx hy

/-- A convex function differentiable within its domain at a feasible base point lies above the
tangent plane determined by the canonical within-set gradient there. -/
theorem lower_tangent_plane
    (hf_conv : ConvexOn ℝ Q f)
    (x : E) (hx : x ∈ Q) (hf_diff : DifferentiableWithinAt ℝ f Q x) (y : E) (hy : y ∈ Q) :
    f y ≥ f x + inner ℝ (gradientWithin f Q x) (y - x) :=
  lower_tangent_plane_of_hasGradientWithinAt hf_conv x hx (gradientWithin f Q x)
    hf_diff.hasGradientWithinAt y hy

end ConvexOn

/-- A function differentiable within a convex set is convex there exactly when it lies above
each tangent plane determined by its within-set gradient at a feasible point. -/
theorem convexOn_iff_lower_tangent_plane
    {Q : Set E} {f : E → ℝ}
    (hQ : Convex ℝ Q)
    (hf_diff : DifferentiableOn ℝ f Q) :
    ConvexOn ℝ Q f ↔
      ∀ ⦃x⦄, x ∈ Q → ∀ ⦃y⦄, y ∈ Q →
        f y ≥ f x + inner ℝ (gradientWithin f Q x) (y - x) := by
  constructor
  · intro hf_conv x hx y hy
    exact hf_conv.lower_tangent_plane x hx (hf_diff x hx) y hy
  · intro hlower
    refine convexOn_of_forall_linear_support
      (g := fun x ↦ (InnerProductSpace.toDual ℝ E (gradientWithin f Q x)).toLinearMap) hQ ?_
    intro x hx y hy
    change f x + InnerProductSpace.toDual ℝ E (gradientWithin f Q x) (y - x) ≤ f y
    rw [InnerProductSpace.toDual_apply_apply]
    exact hlower hx hy

/-- On a convex set, a `C¹` function is convex exactly when it lies above each tangent plane
determined by its within-set gradient. -/
theorem convexOn_iff_lower_tangent_plane_of_contDiffOn
    {Q : Set E} {f : E → ℝ}
    (hQ : Convex ℝ Q)
    (hf_C1 : ContDiffOn ℝ 1 f Q) :
    ConvexOn ℝ Q f ↔
      ∀ ⦃x⦄, x ∈ Q → ∀ ⦃y⦄, y ∈ Q →
        f y ≥ f x + inner ℝ (gradientWithin f Q x) (y - x) :=
  convexOn_iff_lower_tangent_plane hQ hf_C1.differentiableOn_one

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Ring

/-! # Affine models with an explicit first-order field -/

@[expose] public section

noncomputable section

open InnerProductSpace

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The affine model of `f` at `x` with an explicit first-order field `g`. -/
def affineModelAt (f : E → ℝ) (g : E → E) (x : E) : E → ℝ :=
  fun y ↦ f x + inner ℝ (g x) (y - x)

/-- Evaluating `affineModelAt f g x` adds the inner product of `g x` with `y - x` to `f x`. -/
@[simp] theorem affineModelAt_apply (f : E → ℝ) (g : E → E) (x y : E) :
    affineModelAt f g x y =
      f x + inner ℝ (g x) (y - x) :=
  rfl

namespace ReasLib.Analysis.Convex

/-- The affine model at `xBar` with first-order field `g` is convex on every convex set `s`. -/
theorem affineModelAt_convexOn
    (s : Set E) (hs : Convex ℝ s) (f : E → ℝ) (g : E → E) (xBar : E) :
    ConvexOn ℝ s (affineModelAt f g xBar) := by
  have hAffine :
      ConvexOn ℝ s
        (fun x : E ↦
          inner ℝ (g xBar) x +
            (f xBar - inner ℝ (g xBar) xBar)) := by
    exact
      ((innerSL ℝ (g xBar)).convexOn hs).add_const
        (f xBar - inner ℝ (g xBar) xBar)
  refine hAffine.congr ?_
  intro x _
  change
    inner ℝ (g xBar) x + (f xBar - inner ℝ (g xBar) xBar) =
      f xBar + inner ℝ (g xBar) (x - xBar)
  rw [inner_sub_right]
  ring

end ReasLib.Analysis.Convex

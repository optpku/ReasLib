/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Tactic.Ring

/-!
# Affine models at a sample point

A sample point `y`, a value `fy`, and a slope vector `g` determine the
affine map `x ↦ fy + ⟪g, x - y⟫`. If the value is sampled from a convex
function and the slope is a subgradient at the sample point, this map
is a global lower bound on the function over its convex domain.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic
  Course* (2004), Chapter 3.
-/

@[expose] public section

noncomputable section

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The affine map with value `fy` at the sample point `y` and slope `g`. If `fy = f y` and
`g` is a subgradient there, this map supports `f` from below. -/
def sampledAffineMinorant (y g : E) (fy : ℝ) : E →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ E (fy - inner ℝ g y) +
    LinearMap.toAffineMap (((innerSL ℝ) g).toLinearMap)

/-- At `x`, the affine map sampled at `y` evaluates to `fy + ⟪g, x - y⟫`. -/
@[simp] theorem sampledAffineMinorant_apply (y g x : E) (fy : ℝ) :
    sampledAffineMinorant y g fy x = fy + inner ℝ g (x - y) := by
  simp [sampledAffineMinorant, sub_eq_add_neg, inner_add_right, inner_neg_right]
  ring

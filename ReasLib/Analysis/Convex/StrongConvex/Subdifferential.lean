/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.StrongConvex.Seminorm
public import ReasLib.Analysis.Convex.Subdifferential.WithTop
import ReasLib.Analysis.Convex.StrongConvex
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Linarith

/-!
# Quadratic support from a subgradient

A subgradient of a strongly convex function relative to a feasible set gives
an affine lower bound strengthened by `(μ / 2) * ‖y - x‖²`. Subtracting the
linear subgradient term makes the base point a minimizer on the set and
preserves the strong convexity modulus, so the strengthened inequality
follows from quadratic growth at that minimizer.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapter 3.
-/

public section

universe u

namespace StrongConvexOn

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `f` is `μ`-strongly convex on `Q`, then a subgradient `g` of `f` at `x`
relative to `Q` gives the quadratic affine lower bound
`f y ≥ f x + ⟪g, y - x⟫ + (μ / 2) * ‖y - x‖ ^ 2` for every `y ∈ Q`. -/
-- The subgradient inequality makes `x` a minimizer of the linearly tilted objective on `Q`.
-- The tilt preserves strong convexity, so quadratic growth at the minimizer gives the bound.
theorem lower_bound_of_mem_subdifferentialWithin
    {Q : Set E} {μ : ℝ} {f : E → ℝ} {x y g : E}
    (hf : StrongConvexOn Q μ f)
    (hg : g ∈ subdifferentialWithin Q f x) (hy : y ∈ Q) :
    f y ≥ f x + inner ℝ g (y - x) + (μ / 2) * ‖y - x‖ ^ (2 : ℕ) := by
  rcases mem_subdifferentialWithin_iff.mp hg with ⟨hx, hsubgrad⟩
  let k : E → ℝ := fun z ↦ -inner ℝ g z + f z
  have hlinear : ConvexOn ℝ Q (fun z ↦ -inner ℝ g z) := by
    have htilt : (⇑(innerSL ℝ (-g))) = (fun z ↦ -inner ℝ g z) := by
      funext z
      rw [innerSL_apply_apply, inner_neg_left]
    simpa only [ContinuousLinearMap.coe_coe, htilt] using
      ((innerSL ℝ (-g)).toLinearMap).convexOn hf.1
  have hk : StrongConvexOn Q μ k := by
    change StrongConvexOn Q μ ((fun z : E ↦ -inner ℝ g z) + f)
    exact hf.add_convexOn hlinear
  have hxmin : IsMinOn k Q x := by
    intro z hz
    have hzsub := hsubgrad hz
    rw [inner_sub_right] at hzsub
    change -inner ℝ g x + f x ≤ -inner ℝ g z + f z
    linarith
  have hkbound :=
    hk.quadratic_growth_of_isMinOn_of_mem hx hxmin y hy
  dsimp [k] at hkbound
  rw [inner_sub_right]
  linarith

end StrongConvexOn

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.WithTop

/-!
# Strict positivity on a constraint set

`StrictlyPositiveOn Q f` requires the sum of `f y` and the affine support value
`f x + inner ℝ g (y - x)` to be nonnegative for every pair `x, y` in `Q` and every
whole-space subgradient `g` of `f` at `x`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 7.
-/

@[expose] public section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A real-valued function `f` is strictly positive on `Q` if
`0 ≤ f y + f x + inner ℝ g (y - x)` for every `x, y ∈ Q` and every
whole-space subgradient `g` of `f` at `x`. -/
def StrictlyPositiveOn (Q : Set E) (f : E → ℝ) : Prop :=
  ∀ ⦃x y g : E⦄, x ∈ Q → y ∈ Q → g ∈ subdifferentialWithin Set.univ f x →
    0 ≤ f y + f x + inner ℝ g (y - x)

/-- Strict positivity on `Q` gives the defining nonnegativity inequality at any pair
`x, y ∈ Q` and any whole-space subgradient `g` at `x`. -/
theorem StrictlyPositiveOn.inequality
    {Q : Set E} {f : E → ℝ} (hf : StrictlyPositiveOn Q f)
    {x y g : E} (hx : x ∈ Q) (hy : y ∈ Q) (hg : g ∈ subdifferentialWithin Set.univ f x) :
    0 ≤ f y + f x + inner ℝ g (y - x) :=
  hf hx hy hg

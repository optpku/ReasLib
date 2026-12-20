/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.NormalCone.Inward
public import ReasLib.Analysis.Convex.EffectiveDomain

/-!
# Inward normal cones to finite-value sublevels

For an extended-real function, consider the points at which the function
is finite and its value is at most the value at a base point. A vector
`-g` belongs to the inward normal cone of this sublevel at the base
point exactly when `g` pairs nonnegatively with the displacement from
each point of the sublevel back to the base point.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 3.
-/

public section

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The vector `-g` belongs to the inward normal cone at `x0` to the finite-value sublevel
set at height `f x0` exactly when the inner product of `g` with the reverse displacement
`x0 - x` is nonnegative at every finite-value point `x` with `f x ≤ f x0`. -/
theorem neg_mem_inwardNormalCone_sublevel_iff {f : V → EReal} {x0 g : V} :
    (-g) ∈ inwardNormalCone {x | x ∈ finite_domain f ∧ f x ≤ f x0} x0 ↔
      ∀ ⦃x : V⦄, x ∈ finite_domain f → f x ≤ f x0 → 0 ≤ inner ℝ g (x0 - x) := by
  rw [neg_mem_inwardNormalCone_iff]
  constructor
  · intro hg x hx hxlevel
    exact hg x ⟨hx, hxlevel⟩
  · intro hg x hx
    exact hg hx.1 hx.2

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar

/-!
# Inward normal cones

The inward normal cone of a set at a base point is the inner dual of
the set of displacements from that point. Its members pair nonnegatively
with every forward displacement. Membership of a negated vector can
equivalently be tested against the reverse displacements.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 3.
-/

@[expose] public section

open scoped Pointwise

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The inward normal cone to a set `Q` at `xBar` is the inner dual of the displacement
set `Q - xBar`. The set and the base point are arbitrary. -/
noncomputable abbrev inwardNormalCone (Q : Set V) (xBar : V) : ProperCone ℝ V :=
  ProperCone.innerDual (Q -ᵥ ({xBar} : Set V))

/-- A vector `g` belongs to the inward normal cone at `xBar` exactly when its inner product
with every displacement `x - xBar` for `x ∈ Q` is nonnegative. -/
theorem mem_inwardNormalCone_iff {Q : Set V} {xBar g : V} :
    g ∈ inwardNormalCone Q xBar ↔ ∀ x ∈ Q, 0 ≤ inner ℝ g (x - xBar) := by
  simp only [inwardNormalCone, ProperCone.mem_innerDual, Set.vsub_singleton,
    Set.forall_mem_image, vsub_eq_sub, real_inner_comm g]

/-- The negated vector `-g` belongs to the inward normal cone at `xBar` exactly when `g`
has nonnegative inner product with every reverse displacement `xBar - x` for `x ∈ Q`. -/
theorem neg_mem_inwardNormalCone_iff {Q : Set V} {xBar g : V} :
    -g ∈ inwardNormalCone Q xBar ↔ ∀ x ∈ Q, 0 ≤ inner ℝ g (xBar - x) := by
  simp only [mem_inwardNormalCone_iff, inner_neg_left, ← inner_neg_right, neg_sub]

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
-/

module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Carathéodory's theorem and sparse convex combinations

Every point in a finite-dimensional convex hull lies in the hull of an
affinely independent subset with at most one more point than the affine
dimension. In the hull of a union of convex sets, a sparse representation
can use points taken from distinct labeled sets. For a finite family in
`ℝⁿ` with real costs, a convex combination can be reduced to at most `n + 1`
indices while preserving its barycenter and keeping the weighted cost at
most its original value.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 3.14.
-/

public section

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable {E : Type*} [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E]

/-- In a finite-dimensional vector space over an ordered field, a point in the convex hull of
`X` lies in the convex hull of an affinely independent finite subset of `X`. Its cardinality
is at most one plus the dimension of the direction of `affineSpan 𝕜 X`. -/
theorem exists_affineIndependent_convexCombination_of_mem_convexHull
    {X : Set E} {v : E} (hv : v ∈ convexHull 𝕜 X) :
    ∃ t : Finset E,
      (t : Set E) ⊆ X ∧
      AffineIndependent 𝕜 ((↑) : t → E) ∧
      v ∈ convexHull 𝕜 (t : Set E) ∧
      t.card ≤ Module.finrank 𝕜 (affineSpan 𝕜 X).direction + 1 := by
  let t := Caratheodory.minCardFinsetOfMemConvexHull hv
  refine ⟨t, Caratheodory.minCardFinsetOfMemConvexHull_subseteq hv,
    Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hv,
    Caratheodory.mem_minCardFinsetOfMemConvexHull hv, ?_⟩
  have ht_card :
      Fintype.card t ≤ Module.finrank 𝕜 (vectorSpan 𝕜 (Set.range ((↑) : t → E))) + 1 := by
    simpa using
      (Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hv).card_le_finrank_succ
  have ht_range_subset : Set.range ((↑) : t → E) ⊆ X := by
    rw [Subtype.range_coe_subtype]
    exact Caratheodory.minCardFinsetOfMemConvexHull_subseteq hv
  have ht_finrank :
      Module.finrank 𝕜 (vectorSpan 𝕜 (Set.range ((↑) : t → E))) ≤
        Module.finrank 𝕜 (affineSpan 𝕜 X).direction := by
    rw [direction_affineSpan]
    exact Submodule.finrank_mono (vectorSpan_mono 𝕜 ht_range_subset)
  have ht_bound :
      Fintype.card t ≤ Module.finrank 𝕜 (affineSpan 𝕜 X).direction + 1 :=
    ht_card.trans <| by simpa [add_comm] using add_le_add_right ht_finrank 1
  simpa using ht_bound

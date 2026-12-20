/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron
import Mathlib.Algebra.Group.Pointwise.Set.Lattice
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Choose
import ReasLib.Analysis.Convex.FinitelyGeneratedCone.Closed
import ReasLib.Analysis.Convex.MatrixPolyhedron.MinkowskiWeyl
import ReasLib.Analysis.Convex.RecessionCone.BoundedSum
import ReasLib.Data.Set.Union

/-!
# Convex hulls of polyhedra with a common recession cone

The convex hull of a finite union of real matrix polyhedra is polyhedral when
every member has the same recession cone. For nonempty members, their bounded
polytope parts can be combined into a single polytope while the common recession
cone is retained.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 4.9.
-/

public section

open scoped Pointwise

/-- The convex hull of a finite union of real matrix polyhedra is a polyhedron when all
members of the family have the same recession cone. -/
theorem convexHull_iUnion_polyhedra_is_polyhedron_of_identical_recessionCone
    {n : ℕ} {ι : Type*} (s : Finset ι) (P : ι → Set (Fin n → ℝ))
    (hP_polyhedron : ∀ i ∈ s, is_polyhedron (P i))
    (hP_recession : ∀ i ∈ s, ∀ j ∈ s, recessionCone ℝ (P i) = recessionCone ℝ (P j)) :
    is_polyhedron (convexHull ℝ (⋃ i ∈ s, P i)) := by
  classical
  let t := s.filter (fun i ↦ (P i).Nonempty)
  rw [← Set.iUnion_filter_nonempty_eq_iUnion s P]
  change is_polyhedron (convexHull ℝ (⋃ i ∈ t, P i))
  by_cases ht : t.Nonempty
  · have hmem (i : ↥t) : (i : ι) ∈ s ∧ (P i).Nonempty :=
      Finset.mem_filter.mp i.property
    obtain ⟨j, hj⟩ := ht
    let j₀ : ↥t := ⟨j, hj⟩
    have hdecomp (i : ↥t) :
        ∃ Q : Set (Fin n → ℝ), Q.IsPolytope ℝ ∧ ∃ q : ℕ, ∃ rays : Fin q → Fin n → ℝ,
          P i = Q + Conic.finitelyGeneratedCone (R := ℝ) rays :=
      is_polyhedron_iff_eq_polytope_add_finitely_generated_cone.mp
        (hP_polyhedron i (hmem i).1)
    choose Q hQ q rays hrepr using hdecomp
    -- In each nonempty member, the closed cone in its presentation is its recession cone.
    have hrec (i : ↥t) : recessionCone ℝ (P i) =
        Conic.finitelyGeneratedCone (R := ℝ) (rays i) := by
      have hQ_nonempty : (Q i).Nonempty := by
        obtain ⟨x, hx⟩ := (hmem i).2
        rw [hrepr i] at hx
        obtain ⟨y, hy, _, _, _⟩ := Set.mem_add.mp hx
        exact ⟨y, hy⟩
      rw [hrepr i]
      apply recessionCone_add_eq_of_isBounded_of_isClosed
        (Q i) (PointedCone.hull ℝ (Set.range (rays i))) (hQ i).isBounded hQ_nonempty
      rw [Matrix.coe_columnCone_eq_hull_range]
      exact Matrix.isClosed_columnCone (rays i)
    let C := PointedCone.hull ℝ (Set.range (rays j₀))
    have hcommon (i : ↥t) : P i = Q i + (C : Set (Fin n → ℝ)) := by
      rw [hrepr i, ← hrec i, hP_recession i (hmem i).1 j₀ (hmem j₀).1, hrec j₀]
    choose V hV hQV using hQ
    have hvertices :
        convexHull ℝ (⋃ i : ↥t, Q i) = convexHull ℝ (⋃ i : ↥t, V i) := by
      apply Set.Subset.antisymm
      · refine convexHull_min (Set.iUnion_subset fun i ↦ ?_) (convex_convexHull ℝ _)
        rw [hQV i]
        exact convexHull_mono (Set.subset_iUnion V i)
      · refine convexHull_mono (Set.iUnion_subset fun i ↦ ?_)
        exact (show V i ⊆ Q i by rw [hQV i]; exact subset_convexHull ℝ _).trans
          (Set.subset_iUnion Q i)
    have hunion : (⋃ i ∈ t, P i) = ⋃ i : ↥t, P i :=
      Set.biUnion_eq_iUnion (↑t : Set ι) (fun i _ ↦ P i)
    rw [hunion]
    simp_rw [hcommon]
    rw [← Set.iUnion_add, convexHull_add, C.convex.convexHull_eq, hvertices]
    exact is_polyhedron_iff_eq_polytope_add_finitely_generated_cone.mpr
      ⟨_, ⟨_, Set.finite_iUnion hV, rfl⟩, q j₀, rays j₀, rfl⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
    simpa using (is_polyhedron.empty (n := n))

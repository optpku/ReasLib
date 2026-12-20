/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral.FiniteGeneration
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Topology.MetricSpace.Bounded
import ReasLib.Analysis.Convex.MixedHull

/-!
# Polyhedral approximation inside a convex set

A nonempty closed bounded convex set in real coordinate space, contained
in the interior of a convex set, fits inside the interior of a polyhedron
that itself lies in the outer set's interior. The polyhedron is constructed
as the convex hull of a finite set.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 20.
-/

public section

open Topology

/-- A nonempty closed bounded convex set `C` in real coordinate space contained in
the interior of a convex set `D` lies in the interior of some polyhedral convex set
`P` contained in the interior of `D`. -/
theorem Convex.exists_polyhedral_between_interiors
    (n : ℕ) (C D : Set (Fin n → ℝ))
    (hCne : C.Nonempty) (hCclosed : IsClosed C)
    (hCbounded : Bornology.IsBounded C) (hCconv : Convex ℝ C)
    (hDconv : Convex ℝ D) (hCD : C ⊆ interior D) :
    ∃ P : Set (Fin n → ℝ),
      IsPolyhedralConvexSet n P ∧ P ⊆ interior D ∧ C ⊆ interior P := by
  have hCcompact : IsCompact C :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨hCclosed, hCbounded⟩
  have hInteriorNhds : interior D ∈ nhdsSet C :=
    isOpen_interior.mem_nhdsSet.mpr hCD
  obtain ⟨u, hCsubsetInteriorHull, hHullSubsetInteriorD⟩ :=
    Convex.exists_subset_interior_convexHull_finset_of_isCompact
      hCconv hCcompact hInteriorNhds
  refine ⟨convexHull ℝ (u : Set (Fin n → ℝ)), ?_, hHullSubsetInteriorD, hCsubsetInteriorHull⟩
  simpa only [mixedConvexHull_empty_directions_eq_convexHull] using
    isPolyhedralConvexSet_mixedConvexHull u.finite_toSet
      (Set.finite_empty : (∅ : Set (Fin n → ℝ)).Finite)

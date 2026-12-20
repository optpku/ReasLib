/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.OpenCover.FiniteIntersections
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Compact images and finite open covers

The range of a continuous map from a compact space is contained in a finite union
of members of any open cover of its codomain. When the domain is nonempty and the
cover is closed under nonempty finite intersections, the finite subfamily can be
chosen nonempty and closed under those intersections.

## References

* J. P. May, *A Concise Course in Algebraic Topology*, Chapter 2, Section 7.
-/

@[expose] public section

universe u v

variable {ι : Type v} {X : Type u} [TopologicalSpace X]

namespace TopologicalSpace.IsOpenCover

/-- The image of a continuous map from a compact space lies in a finite union of members of an
open cover. The domain may be empty. -/
theorem exists_finset_covering_range
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (O : ι → TopologicalSpace.Opens X)
    (hO : TopologicalSpace.IsOpenCover O)
    (f : C(K, X)) :
    ∃ T : Finset ι, Set.range f ⊆ ⋃ i ∈ T, (O i : Set X) := by
  -- The compact image of `f` admits a finite subcover by members of the ambient open cover.
  have hcompact : IsCompact (Set.range f) := by
    simpa using isCompact_range f.continuous
  have hsU : Set.range f ⊆ ⋃ i, (O i : Set X) := by
    intro y hy
    rcases hy with ⟨k, rfl⟩
    obtain ⟨i, hi⟩ := hO.exists_mem (f k)
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨T, hT⟩ :=
    hcompact.elim_finite_subcover (fun i ↦ (O i : Set X)) (fun i ↦ (O i).isOpen) hsU
  exact ⟨T, hT⟩

/-- In an open cover closed under nonempty finite intersections, the image of a continuous map
from a nonempty compact space lies in the union of a nonempty finite intersection-closed stage. -/
theorem exists_stage_covering_range
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    (O : ι → TopologicalSpace.Opens X)
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : ClosedUnderNonemptyFiniteIntersections O)
    (f : C(K, X)) :
    ∃ S : FiniteIntersectionStage O,
      Set.range f ⊆ ⋃ i ∈ (S : Finset ι), (O i : Set X) := by
  obtain ⟨T, hT⟩ := exists_finset_covering_range O hO f
  have hT_nonempty : T.Nonempty := by
    rcases ‹Nonempty K› with ⟨k⟩
    rcases Set.mem_iUnion₂.mp (hT ⟨k, rfl⟩) with ⟨i, hiT, _⟩
    exact ⟨i, hiT⟩
  obtain ⟨S, hTS⟩ := hinter.exists_nonempty_stage O T hT_nonempty
  refine ⟨S, ?_⟩
  intro z hz
  rcases Set.mem_iUnion₂.mp (hT hz) with ⟨i, hiT, hzi⟩
  exact Set.mem_iUnion₂.mpr ⟨i, hTS hiT, hzi⟩

end TopologicalSpace.IsOpenCover

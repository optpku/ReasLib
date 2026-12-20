/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.OpenCover.FiniteIntersections
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Data.Set.Finite.Basic

/-!
# Paths subordinate to a finite open cover

Let a finite open cover consist of path-connected sets with a common
base point, and suppose each intersection of a nonempty finite
subfamily is again a cover member. For every endpoint, one can choose
a path from the base point lying in every cover member that contains
the endpoint. The path is chosen inside the intersection of those members.
-/

public section

universe u v

open unitInterval

namespace TopologicalSpace.IsOpenCover

variable {ι : Type v} {X : Type u} [TopologicalSpace X]

/-- In a finite open cover by path-connected members sharing a basepoint `x` and closed under
nonempty finite intersections, one can simultaneously choose a path from `x` to each `y` that stays
in every cover member containing `y`. -/
theorem exists_compatible_basepoint_paths
    (O : ι → TopologicalSpace.Opens X)
    [Finite ι]
    (hO : TopologicalSpace.IsOpenCover O)
    (x : X) (hx : ∀ i, x ∈ O i)
    (hpath : ∀ i, PathConnectedSpace (O i))
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O) :
    ∃ γ : ∀ y : X, Path x y,
      ∀ (i : ι) (y : X), y ∈ O i → ∀ t : I, γ y t ∈ O i := by
  classical
  -- The cover members through each endpoint form a nonempty finite family.
  let coverAt : X → Finset ι := fun y ↦ (Set.toFinite {i | y ∈ O i}).toFinset
  have mem_coverAt (i : ι) (y : X) : i ∈ coverAt y ↔ y ∈ O i :=
    Set.Finite.mem_toFinset _
  have coverAt_nonempty (y : X) : (coverAt y).Nonempty := by
    obtain ⟨i, hi⟩ := hO.exists_mem y
    exact ⟨i, (mem_coverAt i y).2 hi⟩
  -- Their intersection is itself a cover member.
  choose center center_eq using fun y ↦ hinter (coverAt y) (coverAt_nonempty y)
  have center_mem (y : X) : y ∈ O (center y) := by
    rw [← center_eq y, Finset.inf'_eq_inf]
    change y ∈ (((coverAt y).inf O : TopologicalSpace.Opens X) : Set X)
    rw [TopologicalSpace.Opens.coe_finset_inf]
    simp [mem_coverAt]
  have center_le {i : ι} {y : X} (hyi : y ∈ O i) : O (center y) ≤ O i := by
    rw [← center_eq y, Finset.inf'_eq_inf]
    exact Finset.inf_le ((mem_coverAt i y).2 hyi)
  -- Both endpoints lie in this member, so a path inside it meets every containment condition.
  have joined (y : X) : JoinedIn (O (center y) : Set X) x y :=
    (isPathConnected_iff_pathConnectedSpace.mpr (hpath (center y))).joinedIn
      x (hx (center y)) y (center_mem y)
  refine ⟨fun y ↦ (joined y).somePath, ?_⟩
  intro i y hyi t
  exact center_le hyi ((joined y).somePath_mem t)

end TopologicalSpace.IsOpenCover

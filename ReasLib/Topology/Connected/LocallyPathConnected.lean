/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ze Yuan, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Local path connectedness

A space is locally path connected exactly when its open path-connected sets
form a basis. Equivalently, each neighborhood of a point contains a smaller
neighborhood whose points can all be joined to that point by paths in the
original neighborhood. This module also provides the instance for binary
products of locally path-connected spaces.

## References

* J. Peter May, *A Concise Course in Algebraic Topology*, Chapter 3, Section 1
  (the neighborhood and basis criteria).
-/

public section

universe u

variable {X : Type u} [TopologicalSpace X]

open TopologicalSpace

/-- Local path connectedness is equivalent to every neighborhood of a point containing
a neighborhood whose points can be joined to that point by paths staying in the original set. -/
theorem locallyPathConnectedSpace_iff_has_smaller_joinedIn_neighborhoods :
    LocallyPathConnectedSpace X ↔
      ∀ x : X, ∀ U : Set X, U ∈ nhds x →
        ∃ V : Set X, V ∈ nhds x ∧ ∀ ⦃y : X⦄, y ∈ V → JoinedIn U x y := by
  constructor
  · intro hX x U hU
    -- Local instance justification (proof-local temporary data): use the hypothesis to access the canonical path-component API.
    letI : LocallyPathConnectedSpace X := hX
    exact ⟨pathComponentIn U x, pathComponentIn_mem_nhds hU, fun _ hy ↦ hy⟩
  · intro h
    rw [locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds]
    intro x u hu hxu
    rcases h x u (hu.mem_nhds hxu) with ⟨V, hV, hJoined⟩
    exact Filter.mem_of_superset hV fun _ hy ↦ hJoined hy

/-- A topological space is locally path connected exactly when its topology has a basis
of open path-connected sets. The forward implication uses the open path-connected
neighborhood basis at each point, and the converse constructs path-connected neighborhood
bases from `IsTopologicalBasis.nhds_hasBasis`. -/
theorem locallyPathConnectedSpace_iff_isTopologicalBasis_isOpen_isPathConnected :
    LocallyPathConnectedSpace X ↔
      IsTopologicalBasis {s : Set X | IsOpen s ∧ IsPathConnected s} where
  mp h := by
    -- Local instance justification (proof-local temporary data): use the hypothesis to access Mathlib's canonical open path-connected neighborhood basis.
    letI : LocallyPathConnectedSpace X := h
    exact .of_hasBasis_nhds fun x ↦
      (isOpen_isPathConnected_basis x).congr
        (by simp [and_assoc, and_comm])
        (fun _ _ ↦ rfl)
  mpr h :=
    LocallyPathConnectedSpace.of_bases (fun x ↦ h.nhds_hasBasis) fun _ _ hs ↦ hs.1.2

/-- A binary product of locally path-connected spaces is locally path connected. -/
instance Prod.instLocallyPathConnectedSpace {Y : Type*} [TopologicalSpace Y]
    [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace Y] :
    LocallyPathConnectedSpace (X × Y) :=
  LocallyPathConnectedSpace.of_bases
    (fun x : X × Y ↦ (path_connected_basis x.1).prod_nhds (path_connected_basis x.2))
    (fun _ _ h ↦ h.1.2.prod h.2.2)

end

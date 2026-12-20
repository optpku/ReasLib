/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Topology.ContinuousOn

/-!
# Finite covers by open or closed sets

A `Set.FiniteOpenClosedCover` consists of finitely many subsets whose union is the
whole space, with each subset either open or closed. `Set.ContinuousOnCover`
expresses continuity on each subset. For the one-piece cover by the whole space,
this condition is equivalent to continuity.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 1.
-/

@[expose] public section

universe u v w

namespace Set

/-- A finite cover by sets that are each open or closed. -/
structure FiniteOpenClosedCover (α : Type u) [TopologicalSpace α] where
  Index : Type v
  instFintypeIndex : Fintype Index
  pieces : Index → Set α
  pieces_topology : ∀ i, IsOpen (pieces i) ∨ IsClosed (pieces i)
  iUnion_eq_univ : (⋃ i, pieces i) = univ

/-- A function is continuous on the cover if it is continuous on each piece. -/
def ContinuousOnCover {α : Type u} {β : Type w} [TopologicalSpace α] [TopologicalSpace β]
    (f : α → β) (cover : FiniteOpenClosedCover.{u, v} α) : Prop :=
  ∀ i, ContinuousOn f (cover.pieces i)

/-- The one-piece finite open-or-closed cover whose only piece is the whole space. -/
def FiniteOpenClosedCover.singleton (α : Type u) [TopologicalSpace α] :
    FiniteOpenClosedCover.{u, v} α where
  Index := PUnit
  instFintypeIndex := inferInstance
  pieces := fun _ ↦ univ
  pieces_topology := fun _ ↦ Or.inl isOpen_univ
  iUnion_eq_univ := iUnion_eq_univ_iff.mpr fun x ↦ ⟨PUnit.unit, mem_univ x⟩

/-- Continuity on the one-piece cover of the whole space is global continuity. -/
@[simp]
theorem continuousOnCover_singleton {α : Type u} {β : Type w}
    [TopologicalSpace α] [TopologicalSpace β] (f : α → β) :
    ContinuousOnCover f (FiniteOpenClosedCover.singleton.{u, v} α) ↔ Continuous f := by
  constructor
  · exact fun h ↦ continuousOn_univ.mp (h PUnit.unit)
  · exact fun h _ ↦ h.continuousOn

end Set

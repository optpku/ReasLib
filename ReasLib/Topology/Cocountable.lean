/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Constructions
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order

/-!
# Cocountable topology

The cocountable-open predicate on an arbitrary type and the cocountable topology it generates.
-/

universe u

@[expose] public section Cocountable

/-- A set is cocountable-open if it is empty or its complement is countable. -/
public def IsCocountableOpen (X : Type u) (E : Set X) : Prop :=
  E = ∅ ∨ (Set.univ \ E).Countable

/-- The whole space is cocountable-open. -/
public lemma cocountable_isOpen_univ (X : Type u) : IsCocountableOpen X (Set.univ : Set X) := by
  right
  simpa using (Set.countable_empty : (∅ : Set X).Countable)

/-- Intersections of cocountable-open sets are cocountable-open. -/
public lemma cocountable_isOpen_inter (X : Type u) (s t : Set X) :
    IsCocountableOpen X s → IsCocountableOpen X t → IsCocountableOpen X (s ∩ t) := by
  intro hs ht
  rcases hs with rfl | hsCount
  · left
    simp
  · rcases ht with rfl | htCount
    · left
      simp
    · right
      simpa [Set.sdiff_inter] using hsCount.union htCount

/-- Arbitrary unions of cocountable-open sets are cocountable-open. -/
public lemma cocountable_isOpen_sUnion (X : Type u) (S : Set (Set X)) :
    (∀ t ∈ S, IsCocountableOpen X t) → IsCocountableOpen X (⋃₀ S) := by
  intro hS
  by_cases hUnion : (⋃₀ S : Set X) = ∅
  · left
    exact hUnion
  · right
    have hUnionNonempty : (⋃₀ S : Set X).Nonempty := by
      by_contra hNonempty
      apply hUnion
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      intro x hx
      exact hNonempty ⟨x, hx⟩
    rcases hUnionNonempty with ⟨x, hxUnion⟩
    rcases Set.mem_sUnion.mp hxUnion with ⟨t, htS, hxT⟩
    have htComplCount : (Set.univ \ t).Countable := by
      rcases hS t htS with htEmpty | htCount
      · exfalso
        rw [htEmpty] at hxT
        exact hxT
      · exact htCount
    have hsubset : Set.univ \ ⋃₀ S ⊆ Set.univ \ t := by
      intro y hy
      rcases hy with ⟨hyUniv, hyNotUnion⟩
      refine ⟨hyUniv, ?_⟩
      intro hyMemT
      exact hyNotUnion (Set.mem_sUnion.mpr ⟨t, htS, hyMemT⟩)
    exact Set.Countable.mono hsubset htComplCount

/-- The cocountable topology on `X`, whose open sets are exactly the subsets that are empty
or have countable complement. -/
@[reducible] public def cocountableTopology (X : Type u) : TopologicalSpace X :=
  { IsOpen := IsCocountableOpen X
    isOpen_univ := cocountable_isOpen_univ X
    isOpen_inter := cocountable_isOpen_inter X
    isOpen_sUnion := cocountable_isOpen_sUnion X }

end Cocountable

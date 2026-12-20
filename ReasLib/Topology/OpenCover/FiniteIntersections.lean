/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Sets.OpenCover
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Union

/-!
# Finite intersections of open cover members

For an indexed family of opens closed under nonempty finite intersections,
every finite subfamily can be enlarged to a finite subfamily with the same
closure property. A nonempty subfamily can be enlarged to a nonempty one.
The index category has inclusions as morphisms, and taking unions defines
a functor from the nonempty finite intersection-closed subfamilies, ordered
by inclusion, to the index category of their open unions.

## References

* J. P. May, *A Concise Course in Algebraic Topology*, Chapter 2, Section 7.
-/

@[expose] public section

universe u v

open CategoryTheory

variable {ι : Type v} {X : Type u} [TopologicalSpace X]

namespace TopologicalSpace.IsOpenCover

/-- An indexed open cover is closed under nonempty finite intersections when every nonempty finite
intersection of members of the cover is itself another member of the cover. -/
def ClosedUnderNonemptyFiniteIntersections
    (O : ι → TopologicalSpace.Opens (TopCat.of X)) : Prop :=
  ∀ s : Finset ι, ∀ hs : s.Nonempty, ∃ i, s.inf' hs O = O i

/-- The index category of an indexed open cover, whose morphisms are inclusions between cover
members. -/
abbrev Index (O : ι → TopologicalSpace.Opens (TopCat.of X)) :=
  InducedCategory (TopologicalSpace.Opens (TopCat.of X)) O

end TopologicalSpace.IsOpenCover

namespace TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections

/-- Closure under nonempty finite intersections produces a cover member
realizing the binary overlap of two chosen opens. -/
theorem binary_intersection_member
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (i j : ι) :
    ∃ k, O k = O i ⊓ O j := by
  classical
  -- Apply the finite-intersection hypothesis to the two-element subfamily `{i, j}`.
  obtain ⟨k, hk⟩ := hinter ({i, j} : Finset ι) (by simp)
  -- The resulting finite infimum is exactly the binary intersection.
  refine ⟨k, ?_⟩
  simpa [Finset.inf'_insert, Finset.inf'_singleton] using hk.symm

end TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections

namespace TopologicalSpace.IsOpenCover

/-- A finite indexed subfamily is closed under nonempty finite intersections when each nonempty
finite subfamily has its intersection represented by a member of the original finite family. -/
def IsIntersectionClosed (O : ι → TopologicalSpace.Opens X) (S : Finset ι) : Prop :=
  ∀ t : Finset ι, ∀ ht : t.Nonempty, (t : Set ι) ⊆ S → ∃ i ∈ S, t.inf' ht O = O i

/-- The nonempty finite indexed subfamilies that are internally closed under nonempty finite
intersections. Their unions are not required to cover the ambient space. -/
abbrev FiniteIntersectionStage (O : ι → TopologicalSpace.Opens X) :=
  { S : Finset ι // S.Nonempty ∧ IsIntersectionClosed O S }

namespace FiniteIntersectionStage

/-- The open union of the members of a nonempty finite intersection-closed subfamily `S`. -/
abbrev union (O : ι → TopologicalSpace.Opens X) (S : FiniteIntersectionStage O) :
    TopologicalSpace.Opens X :=
  ⨆ i : (S : Finset ι), O i

/-- The carrier of a stage union is the set union indexed by membership in its finset. -/
theorem coe_union (O : ι → TopologicalSpace.Opens X) (S : FiniteIntersectionStage O) :
    (union O S : Set X) = ⋃ i ∈ (S : Finset ι), (O i : Set X) := by
  simp only [union, TopologicalSpace.Opens.coe_iSup, Set.iUnion_subtype]

/-- Inclusion of finite intersection-closed subfamilies induces inclusion of their open unions. -/
theorem union_mono (O : ι → TopologicalSpace.Opens X)
    {S T : FiniteIntersectionStage O} (hST : S ≤ T) : union O S ≤ union O T := by
  -- Each summand of the smaller supremum also appears in the larger supremum.
  refine iSup_le fun i ↦ ?_
  exact le_iSup (fun j : (T : Finset ι) ↦ O j) ⟨i, hST i.2⟩

/-- A point in every member of the family belongs to every nonempty stage union. -/
theorem mem_union_of_forall (O : ι → TopologicalSpace.Opens X)
    (x : X) (hx : ∀ i, x ∈ O i) (S : FiniteIntersectionStage O) : x ∈ union O S := by
  -- Choose any member of the stage and use the corresponding summand.
  obtain ⟨i, hi⟩ := S.2.1
  exact (le_iSup (fun j : (S : Finset ι) ↦ O j) ⟨i, hi⟩) (hx i)

/-- The functor from stages ordered by finset inclusion to the index category of their open
unions. It preserves stage labels and sends each morphism to the induced inclusion of opens. -/
def toUnionIndex (O : ι → TopologicalSpace.Opens X) :
    FiniteIntersectionStage O ⥤ Index (union O) where
  obj S := S
  map hST := InducedCategory.homMk (homOfLE (union_mono O hST.le))
  map_id S := by
    ext
    rfl
  map_comp hST hTU := by
    ext
    rfl

end FiniteIntersectionStage

/-- In a family of opens closed under nonempty finite intersections, every nonempty finite
subfamily can be enlarged to a nonempty finite subfamily internally closed under such intersections. -/
theorem ClosedUnderNonemptyFiniteIntersections.exists_nonempty_stage
    (O : ι → TopologicalSpace.Opens X)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (T : Finset ι) (hT : T.Nonempty) :
    ∃ S : FiniteIntersectionStage O, T ⊆ (S : Finset ι) := by
  classical
  let nonemptySubsets : Finset { t : Finset ι // t ∈ T.powerset.filter Finset.Nonempty } :=
    (T.powerset.filter Finset.Nonempty).attach
  let representative :
      { t : Finset ι // t ∈ T.powerset.filter Finset.Nonempty } → ι := fun t ↦
    Classical.choose (hinter t.1 ((Finset.mem_filter.mp t.2).2))
  let closedCarrier : Finset ι := T ∪ nonemptySubsets.image representative
  have closedCarrier_nonempty : closedCarrier.Nonempty := by
    rcases hT with ⟨i, hi⟩
    exact ⟨i, Finset.mem_union.mpr (Or.inl hi)⟩
  have member_has_original_carrier :
      ∀ j ∈ closedCarrier, ∃ t : Finset ι,
        ∃ ht : t.Nonempty, (t : Set ι) ⊆ T ∧ t.inf' ht O = O j := by
    intro j hj
    rcases Finset.mem_union.mp hj with hjT | hjimage
    · have hj_mem_singleton : j ∈ ({j} : Finset ι) := by
        simp
      have hsingleton_nonempty : ({j} : Finset ι).Nonempty := ⟨j, hj_mem_singleton⟩
      refine ⟨{j}, hsingleton_nonempty, ?_, ?_⟩
      · intro k hk
        have hk' : k = j := by
          simpa using hk
        simpa [hk'] using hjT
      · exact Finset.inf'_singleton (f := O) (b := j)
    · rcases Finset.mem_image.mp hjimage with ⟨t, -, rfl⟩
      refine ⟨t.1, (Finset.mem_filter.mp t.2).2, ?_, ?_⟩
      · exact Finset.mem_powerset.mp (Finset.mem_filter.mp t.2).1
      · -- The chosen representative is defined to realize the finite intersection of `t`.
        simpa [representative] using
          (Classical.choose_spec (hinter t.1 ((Finset.mem_filter.mp t.2).2)))
  -- Replacing each index in a nonempty finite family by a chosen finite intersection of original
  -- cover members turns the whole finite infimum into the infimum over the union of those chosen
  -- carriers.
  have finite_inf_eq_biUnion_carrier_inf :
      ∀ (u : Finset ι) (hu : u.Nonempty) (carrier : ι → Finset ι)
        (hcarrier_nonempty : ∀ j ∈ u, (carrier j).Nonempty)
        (hcarrier_eq : ∀ j (hj : j ∈ u), O j = (carrier j).inf' (hcarrier_nonempty j hj) O)
        (hcarrier_union_nonempty : (u.biUnion carrier).Nonempty),
        u.inf' hu O =
          (u.biUnion carrier).inf' hcarrier_union_nonempty O := by
    intro u hu carrier hcarrier_nonempty hcarrier_eq hcarrier_union_nonempty
    ext x
    rw [Finset.inf'_eq_inf, Finset.inf'_eq_inf]
    rw [TopologicalSpace.Opens.coe_finset_inf, TopologicalSpace.Opens.coe_finset_inf]
    constructor
    · intro hx
      have hxu : ∀ j ∈ u, x ∈ O j := by
        simpa using hx
      have hxcarrier : ∀ j ∈ u, ∀ k ∈ carrier j, x ∈ O k := by
        intro j hj k hk
        have hxj : x ∈ O j := hxu j hj
        rw [hcarrier_eq j hj] at hxj
        rw [Finset.inf'_eq_inf] at hxj
        have hxj' : x ∈ (((carrier j).inf O : TopologicalSpace.Opens X) : Set X) := hxj
        rw [TopologicalSpace.Opens.coe_finset_inf] at hxj'
        have hforall : ∀ k ∈ carrier j, x ∈ O k := by
          simpa using hxj'
        exact hforall k hk
      simpa [Finset.mem_biUnion] using hxcarrier
    · intro hx
      have hxcarrier : ∀ j ∈ u, ∀ k ∈ carrier j, x ∈ O k := by
        simpa [Finset.mem_biUnion] using hx
      have hxu : ∀ j ∈ u, x ∈ O j := by
        intro j hj
        rw [hcarrier_eq j hj, Finset.inf'_eq_inf]
        have hforall : ∀ k ∈ carrier j, x ∈ O k := by
          intro k hk
          exact hxcarrier j hj k hk
        have hxj : x ∈ (((carrier j).inf O : TopologicalSpace.Opens X) : Set X) := by
          rw [TopologicalSpace.Opens.coe_finset_inf]
          simpa using hforall
        exact hxj
      simpa using hxu
  have closedCarrier_closed :
      IsIntersectionClosed O closedCarrier := by
    intro u hu hu_subset
    let carrier : ι → Finset ι := fun j ↦
      if hj : j ∈ closedCarrier then
        Classical.choose (member_has_original_carrier j hj)
      else
        ∅
    have carrier_nonempty : ∀ j ∈ u, (carrier j).Nonempty := by
      intro j hj
      have hjclosed : j ∈ closedCarrier := hu_subset hj
      simpa [carrier, hjclosed] using
        (Classical.choose (Classical.choose_spec (member_has_original_carrier j hjclosed)))
    have carrier_subset : ∀ j ∈ u, ((carrier j : Finset ι) : Set ι) ⊆ T := by
      intro j hj
      have hjclosed : j ∈ closedCarrier := hu_subset hj
      simpa [carrier, hjclosed] using
        (Classical.choose_spec (Classical.choose_spec (member_has_original_carrier j hjclosed))).1
    have carrier_eq : ∀ j (hj : j ∈ u),
        O j = (carrier j).inf' (carrier_nonempty j hj) O := by
      intro j hj
      have hjclosed : j ∈ closedCarrier := hu_subset hj
      symm
      simpa [carrier, hjclosed] using
        (Classical.choose_spec (Classical.choose_spec (member_has_original_carrier j hjclosed))).2
    have carrier_union_nonempty : (u.biUnion carrier).Nonempty := by
      rcases hu with ⟨j, hj⟩
      rcases carrier_nonempty j hj with ⟨k, hk⟩
      exact ⟨k, Finset.mem_biUnion.mpr ⟨j, hj, hk⟩⟩
    have carrier_union_mem :
        u.biUnion carrier ∈ T.powerset.filter Finset.Nonempty := by
      rw [Finset.mem_filter]
      constructor
      · rw [Finset.mem_powerset]
        intro k hk
        rcases Finset.mem_biUnion.mp hk with ⟨j, hj, hkj⟩
        exact carrier_subset j hj hkj
      · exact carrier_union_nonempty
    let carrierStage :
        { t : Finset ι // t ∈ T.powerset.filter Finset.Nonempty } :=
      ⟨u.biUnion carrier, carrier_union_mem⟩
    refine ⟨representative carrierStage, ?_, ?_⟩
    · have hcarrierStage_mem : carrierStage ∈ nonemptySubsets := by
        simp [nonemptySubsets]
      exact Finset.mem_union.mpr <| Or.inr <|
        Finset.mem_image.mpr ⟨carrierStage, hcarrierStage_mem, rfl⟩
    · -- First collapse the finite infimum over `u` to the infimum over the original carriers, then
      -- use the chosen representative of that carrier union.
      calc
        u.inf' hu O
            = (u.biUnion carrier).inf' carrier_union_nonempty O := by
                exact
                  finite_inf_eq_biUnion_carrier_inf
                    u hu carrier carrier_nonempty carrier_eq carrier_union_nonempty
        _ = O (representative carrierStage) := by
              simpa [carrierStage, representative] using
                (Classical.choose_spec (hinter (u.biUnion carrier) carrier_union_nonempty))
  refine ⟨⟨closedCarrier, closedCarrier_nonempty, closedCarrier_closed⟩, ?_⟩
  -- The original finite family sits inside the enlarged intersection-closed carrier.
  intro i hi
  exact Finset.mem_union.mpr (Or.inl hi)

/-- In a family of opens closed under nonempty finite intersections, every finite subfamily
admits a finite enlargement internally closed under nonempty finite intersections. -/
-- Proof sketch: split into the empty and nonempty cases. In the nonempty case, enlarge using the
-- stronger nonempty-stage lemma and then forget the subtype witness.
theorem ClosedUnderNonemptyFiniteIntersections.exists_closed_superset
    (O : ι → TopologicalSpace.Opens X)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (T : Finset ι) :
    ∃ S : Finset ι, T ⊆ S ∧
      IsIntersectionClosed O S := by
  classical
  by_cases hT : T.Nonempty
  · -- In the nonempty case, use the stronger stage construction and forget the nonempty witness.
    obtain ⟨S, hTS⟩ := ClosedUnderNonemptyFiniteIntersections.exists_nonempty_stage O hinter T hT
    exact ⟨S.1, hTS, S.2.2⟩
  · -- In the empty case, the empty finite family is vacuously closed under nonempty intersections.
    refine ⟨∅, ?_, ?_⟩
    · intro i hi
      exact False.elim (hT ⟨i, hi⟩)
    · intro t ht ht_subset
      exfalso
      rcases ht with ⟨i, hi⟩
      have hi_empty : i ∈ (∅ : Finset ι) := ht_subset hi
      simp at hi_empty

end TopologicalSpace.IsOpenCover

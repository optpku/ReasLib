/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen, ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Slice
public import Mathlib.Data.Fintype.Card
public import ReasLib.Combinatorics.Clutter

/-!
# Steiner triple systems

A Steiner triple system is a family of three-element subsets of a finite
ground set such that every pair of points belongs to exactly one triple.
Its order is the size of the ground set. Uniformity makes the family a
clutter, since containment between triples forces equality. On the full
ground set of `Fin n`, the Steiner condition already determines the order.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 2.4.6.
-/

public section

namespace SteinerTripleSystem

universe u

variable {α : Type u}

/-- A Steiner triple system on the finite ground set `E` is a family `S` of triples in `E` such
that every `2`-element subset of `E` lies in exactly one member of `S`. -/
structure IsOn (E : Finset α) (S : Set (Finset α)) : Prop where
  /-- Every triple in the family is contained in the ground set. -/
  subset_ground : ∀ s ∈ S, s ⊆ E
  /-- Every member of the family has cardinality `3`. -/
  sized : S.Sized 3
  /-- Every `2`-element subset of the ground set lies in exactly one triple of the family. -/
  pair_cover : ∀ p, p ∈ E.powersetCard 2 → ∃! s, s ∈ S ∧ p ⊆ s

/-- Build a Steiner triple system witness from ground containment, `3`-uniformity, and exact pair
coverage. -/
def IsOn.ofSubsetGroundSizedAndPairCover
    {E : Finset α} {S : Set (Finset α)}
    (h_subset_ground : ∀ s ∈ S, s ⊆ E)
    (h_sized : S.Sized 3)
    (h_pair_cover : ∀ p, p ∈ E.powersetCard 2 → ∃! s, s ∈ S ∧ p ⊆ s) :
    IsOn E S :=
  ⟨h_subset_ground, h_sized, h_pair_cover⟩

/-- Unfolding specification for `IsOn`. -/
theorem isOn_iff
    {E : Finset α} {S : Set (Finset α)} :
    IsOn E S ↔
      (∀ s ∈ S, s ⊆ E) ∧
        S.Sized 3 ∧
          ∀ p, p ∈ E.powersetCard 2 → ∃! s, s ∈ S ∧ p ⊆ s := by
  constructor
  · intro h
    exact ⟨h.subset_ground, h.sized, h.pair_cover⟩
  · rintro ⟨h_subset_ground, h_sized, h_pair_cover⟩
    exact IsOn.ofSubsetGroundSizedAndPairCover h_subset_ground h_sized h_pair_cover

/-- A Steiner triple system family on `E` is a clutter on the same ground set. -/
theorem isClutterOn
    {E : Finset α} {S : Set (Finset α)}
    (h : IsOn E S) :
    Clutter.IsClutterOn E S := by
  refine Clutter.IsClutterOn.ofSubsetGroundAndAntichain h.subset_ground ?_
  exact h.sized.isAntichain

/-- A Steiner triple system of order `n` is a Steiner system on a ground set of cardinality `n`. -/
structure IsOfOrder (n : ℕ) (E : Finset α) (S : Set (Finset α)) : Prop where
  /-- The ground set has exactly `n` elements. -/
  card_eq : E.card = n
  /-- The family `S` is a Steiner triple system on the ground set `E`. -/
  isOn : IsOn E S

/-- Build a Steiner triple system of order `n` from its cardinality and Steiner-system conditions. -/
def IsOfOrder.ofCardEqAndIsOn
    {n : ℕ} {E : Finset α} {S : Set (Finset α)}
    (h_card_eq : E.card = n)
    (h_isOn : IsOn E S) :
    IsOfOrder n E S :=
  ⟨h_card_eq, h_isOn⟩

/-- The order condition is equivalent to cardinality, containment, 3-uniformity, and unique coverage of every pair. -/
theorem isOfOrder_iff
    {n : ℕ} {E : Finset α} {S : Set (Finset α)} :
    IsOfOrder n E S ↔
      E.card = n ∧
        (∀ s ∈ S, s ⊆ E) ∧
          S.Sized 3 ∧
            (∀ p, p ∈ E.powersetCard 2 → ∃! s, s ∈ S ∧ p ⊆ s) := by
  constructor
  · intro h
    refine ⟨h.card_eq, ?_⟩
    exact ⟨h.isOn.subset_ground, h.isOn.sized, h.isOn.pair_cover⟩
  · rintro ⟨h_card_eq, h_subset_ground, h_sized, h_pair_cover⟩
    refine IsOfOrder.ofCardEqAndIsOn h_card_eq ?_
    exact IsOn.ofSubsetGroundSizedAndPairCover h_subset_ground h_sized h_pair_cover

/-- A Steiner triple system on the universal ground set of `Fin n` has order `n`.
Conversely, a system of order `n` on that ground set satisfies the Steiner conditions. -/
theorem isOfOrder_univ_iff_isOn {n : ℕ} {S : Set (Finset (Fin n))} :
    IsOfOrder n Finset.univ S ↔ IsOn Finset.univ S := by
  constructor
  · intro h
    exact h.isOn
  · intro h
    exact IsOfOrder.ofCardEqAndIsOn (by simp) h

/-- A cyclic step changes the color in the Bose and Skolem constructions. -/
theorem fin3_ne_add_one (i : Fin 3) : i ≠ i + 1 := by
  decide +revert

/-- Two distinct colors in `Fin 3` differ by one cyclic step in one of the two orientations. -/
theorem fin3_eq_add_one_or_eq_add_one (i j : Fin 3) (hij : i ≠ j) :
    j = i + 1 ∨ i = j + 1 := by
  decide +revert

end SteinerTripleSystem

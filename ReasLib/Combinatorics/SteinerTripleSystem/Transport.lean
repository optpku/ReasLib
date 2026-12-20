/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.SteinerTripleSystem

/-!
# Relabeling Steiner triple systems

An embedding of point types transports a Steiner triple system by mapping its
ground set and every block. The images are still triples and every pair in the
image ground set lies in a unique image block. An equivalence of finite types
transports systems on the entire ground type, so a system on any finite type
of cardinality `n` can be relabeled onto `Fin n`.
-/

public section

namespace SteinerTripleSystem

universe u v

variable {α : Type u} {β : Type v}

/-- Transport a Steiner triple system along an embedding of its ground type. -/
theorem IsOn.mapEmbedding {E : Finset α} {S : Set (Finset α)}
    (h : IsOn E S) (f : α ↪ β) :
    IsOn (E.map f) ((fun s : Finset α ↦ s.map f) '' S) := by
  classical
  refine IsOn.ofSubsetGroundSizedAndPairCover ?_ ?_ ?_
  · intro t ht
    rcases ht with ⟨s, hsS, rfl⟩
    exact (Finset.map_subset_map.2 (h.subset_ground s hsS))
  · intro t ht
    rcases ht with ⟨s, hsS, rfl⟩
    simpa using h.sized hsS
  · intro p hp
    have hp' : p ∈ (E.powersetCard 2).map (Finset.mapEmbedding f).toEmbedding := by
      simpa [Finset.powersetCard_map] using hp
    rcases Finset.mem_map.mp hp' with ⟨q, hq, rfl⟩
    rcases h.pair_cover q hq with ⟨s, hs, hsuniq⟩
    refine ⟨s.map f, ?_, ?_⟩
    · exact ⟨⟨s, hs.1, rfl⟩, Finset.map_subset_map.2 hs.2⟩
    · intro t ht
      rcases ht with ⟨htS, hpt⟩
      rcases htS with ⟨u, huS, rfl⟩
      have hqu : q ⊆ u := Finset.map_subset_map.1 hpt
      have hus : u = s := hsuniq u ⟨huS, hqu⟩
      simp [hus]

/-- Transport a Steiner triple system between universal ground sets of finite types by an equivalence. -/
theorem IsOn.mapEquivUniv [Fintype α] [Fintype β] {S : Set (Finset α)}
    (h : IsOn (Finset.univ : Finset α) S) (e : α ≃ β) :
    IsOn (Finset.univ : Finset β) ((fun s : Finset α ↦ s.map e.toEmbedding) '' S) := by
  simpa [Finset.map_univ_equiv] using h.mapEmbedding e.toEmbedding

/-- Relabel a Steiner triple system on a finite type to the canonical ground set `Fin n`. -/
theorem existsOnFin_of_cardEq [Fintype α] {n : ℕ}
    (h : ∃ S : Set (Finset α), IsOn (Finset.univ : Finset α) S)
    (hcard : Fintype.card α = n) :
    ∃ S : Set (Finset (Fin n)), IsOn Finset.univ S := by
  rcases h with ⟨S, hS⟩
  refine ⟨(fun s : Finset α ↦ s.map (Fintype.equivFinOfCardEq hcard).toEmbedding) '' S, ?_⟩
  simpa using hS.mapEquivUniv (Fintype.equivFinOfCardEq hcard)

end SteinerTripleSystem

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Spanning trees and edge counts

A subgraph is a spanning tree when its graph on the ambient vertex type is a
tree. The ambient graph is connected exactly when it has such a subgraph.

A finite spanning tree has one fewer edge than the ambient graph has vertices.
An acyclic graph, including an induced subgraph of a spanning tree, has at most
its vertex count minus one edges, with subtraction in the natural numbers.
-/

public section

namespace SimpleGraph

variable {V : Type*}

namespace Subgraph

variable {G : SimpleGraph V}

/-- A spanning tree of `G` is a subgraph whose spanning coercion is a
tree. -/
@[expose] abbrev IsTreeOnAmbient (T : G.Subgraph) : Prop :=
  T.spanningCoe.IsTree

/-- A subgraph is a spanning tree exactly when its spanning coercion is a tree. -/
theorem isTreeOnAmbient_iff {T : G.Subgraph} :
    T.IsTreeOnAmbient ↔ T.spanningCoe.IsTree :=
  Iff.rfl

/-- A finite spanning tree has one fewer edge than vertices. -/
theorem IsTreeOnAmbient.card_edgeSet_add_one_eq_card_verts [Finite V] {T : G.Subgraph}
    (hT : T.IsTreeOnAmbient) :
    Nat.card T.edgeSet + 1 = Nat.card V := by
  have hcard : T.spanningCoe.Connected ∧ Nat.card T.spanningCoe.edgeSet + 1 = Nat.card V :=
    SimpleGraph.isTree_iff_connected_and_card.mp hT
  simpa [Subgraph.edgeSet_spanningCoe] using hcard.2

/-- Forgetting `T.induce S` to a simple graph agrees with inducing
`T.spanningCoe` on `S`. -/
private theorem coe_induce_eq_spanningCoe_induce (T : G.Subgraph) (S : Set V) :
    (T.induce S).coe = T.spanningCoe.induce S := by
  ext u v
  have hu : (u : V) ∈ S := by simpa only [Subgraph.induce_verts] using u.property
  have hv : (v : V) ∈ S := by simpa only [Subgraph.induce_verts] using v.property
  simp [Subgraph.spanningCoe, SimpleGraph.induce, hu, hv]
  rfl

/-- Inducing a subgraph or inducing its spanning coercion gives the same
edge cardinality. -/
theorem card_edgeSet_induce_eq_card_spanningCoe_induce [Finite V]
    (T : G.Subgraph) (S : Set V) :
    Nat.card ((T.induce S).edgeSet) = Nat.card ((T.spanningCoe.induce S).edgeSet) := by
  have hcoe_edge_card : Nat.card ((T.induce S).coe.edgeSet) = Nat.card ((T.induce S).edgeSet) := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    calc
      ((T.induce S).coe.edgeSet).ncard =
          (Sym2.map ((↑) : (T.induce S).verts → V) '' (T.induce S).coe.edgeSet).ncard := by
            symm
            exact Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
      _ = ((T.induce S).edgeSet).ncard := by
            rw [(T.induce S).image_coe_edgeSet_coe]
  calc
    Nat.card ((T.induce S).edgeSet) = Nat.card ((T.induce S).coe.edgeSet) := hcoe_edge_card.symm
    _ = Nat.card ((T.spanningCoe.induce S).edgeSet) := by
          rw [Subgraph.coe_induce_eq_spanningCoe_induce T S]
          rfl

end Subgraph

/-- A finite forest has at most `Nat.card W - 1` edges. -/
theorem IsAcyclic.card_edgeSet_le_card_verts_sub_one
    {W : Type*} [Finite W] {H : SimpleGraph W} (hH : H.IsAcyclic) :
    Nat.card H.edgeSet ≤ Nat.card W - 1 := by
  classical
  by_cases hW : IsEmpty W
  · have hEmpty : IsEmpty H.edgeSet := by
      refine ⟨?_⟩
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | h u v => exact hW.false u
    rw [@Nat.card_of_isEmpty _ hEmpty]
    exact Nat.zero_le _
  · obtain ⟨K, hHK, -, hK⟩ :=
      SimpleGraph.Connected.exists_isTree_le_of_le_of_isAcyclic
        (G := (⊤ : SimpleGraph W)) (H := H)
        (SimpleGraph.connected_top_iff.mpr (not_isEmpty_iff.mp hW)) le_top hH
    have h_edge_le : Nat.card H.edgeSet ≤ Nat.card K.edgeSet := by
      exact Nat.card_le_card_of_injective _ (Set.inclusion_injective (SimpleGraph.edgeSet_mono hHK))
    have hKcard : Nat.card K.edgeSet + 1 = Nat.card W :=
      (SimpleGraph.isTree_iff_connected_and_card.mp hK).2
    omega

namespace Subgraph

variable {G : SimpleGraph V}

/-- The spanning-coercion induced subgraph of a spanning tree satisfies
the usual forest edge bound. -/
private theorem card_spanningCoe_induce_le_of_isTreeOnAmbient [Finite V]
    {T : G.Subgraph} (hT : T.IsTreeOnAmbient) {S : Set V} :
    Nat.card ((T.spanningCoe.induce S).edgeSet) ≤ Nat.card S - 1 := by
  have hAcyclic : (T.spanningCoe.induce S).IsAcyclic := hT.isAcyclic.induce S
  simpa using IsAcyclic.card_edgeSet_le_card_verts_sub_one (H := T.spanningCoe.induce S) hAcyclic

/-- A finite spanning tree has at most `Nat.card S - 1` edges on every induced vertex
subset `S`. -/
theorem IsTreeOnAmbient.card_edgeSet_induce_le_card_verts_sub_one [Finite V] {T : G.Subgraph}
    (hT : T.IsTreeOnAmbient) {S : Set V} :
    Nat.card ((T.induce S).edgeSet) ≤ Nat.card S - 1 := by
  rw [Subgraph.card_edgeSet_induce_eq_card_spanningCoe_induce T S]
  exact card_spanningCoe_induce_le_of_isTreeOnAmbient hT

end Subgraph

variable (G : SimpleGraph V)

/-- A graph is connected exactly when it has a spanning tree. -/
theorem connected_iff_exists_subgraph_isTreeOnAmbient :
    G.Connected ↔ ∃ T : G.Subgraph, T.IsTreeOnAmbient := by
  constructor
  · intro hG
    rcases hG.exists_isTree_le with ⟨T, hTG, hT⟩
    exact ⟨G.toSubgraph T hTG, by
      simpa [Subgraph.IsTreeOnAmbient, SimpleGraph.toSubgraph, Subgraph.spanningCoe] using hT⟩
  · rintro ⟨T, hT⟩
    exact hT.connected.mono T.spanningCoe_le

end SimpleGraph

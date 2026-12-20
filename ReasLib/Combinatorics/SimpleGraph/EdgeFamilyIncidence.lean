/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.SimpleGraph.IncidenceRank
public import ReasLib.Combinatorics.SimpleGraph.IncidenceDeterminant
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Incidence determinants for connected edge families

For an incidence-independent edge family that generates a connected subgraph other
than a tree, the number of vertices incident to the chosen edges equals the number
of chosen edges. Restricting the unsigned incidence matrix to these vertices and
edges gives a square matrix. Its integer determinant is `2` or `-2` for any
bijection used to index the columns by the support vertices.
-/

public section

namespace SimpleGraph

open Matrix

universe u

variable {V : Type u}

/-- In a connected subgraph whose coerced graph is not a tree, every vertex is incident to
an edge, so the support is the entire vertex set. -/
private lemma support_eq_verts_of_connected_not_isTree {G : SimpleGraph V} {H : G.Subgraph}
    (hconn : H.Connected) (hnotTree : ¬ H.coe.IsTree) :
    H.support = H.verts := by
  have hnotSubsingleton : ¬ Subsingleton H.verts := by
    intro hsub
    obtain ⟨v, hv⟩ := hconn.nonempty
    exact hnotTree (@IsTree.of_subsingleton H.verts ⟨⟨v, hv⟩⟩ hsub H.coe)
  have hnontrivial : Nontrivial H.verts := not_subsingleton_iff_nontrivial.mp hnotSubsingleton
  ext v
  constructor
  · intro hv
    exact H.support_subset_verts hv
  · intro hv
    obtain ⟨w, hvw⟩ :=
      @Subgraph.Preconnected.exists_adj_of_nontrivial _ _ H hnontrivial hconn.preconnected ⟨v, hv⟩
    exact (Subgraph.mem_support H).2 ⟨w, hvw⟩

/-- If the chosen edge family is incidence-independent and its generated subgraph is connected
with a coerced graph that is not a tree, then its support and edge family have equal cardinality. -/
theorem card_support_eq_card_edgeFamily_of_connected_not_isTree (G : SimpleGraph V) [Finite V]
    (F : Set G.edgeSet)
    (hF : IsIncidenceIndependentEdgeFamily G F)
    (hconn : (edgeFamilySubgraph G F).Connected)
    (hnotTree : ¬ (edgeFamilySubgraph G F).coe.IsTree) :
    Nat.card ↥((edgeFamilySubgraph G F).support) = Nat.card ↥F := by
  let H : G.Subgraph := edgeFamilySubgraph G F
  have hsupport : H.support = H.verts := by
    exact support_eq_verts_of_connected_not_isTree (by simpa [H] using hconn)
      (by simpa [H] using hnotTree)
  have hedge_card : Nat.card H.edgeSet = Nat.card ↥F :=
    edgeFamilySubgraph_card_edgeSet_eq_card_family G F
  have hcoe_edge_card : Nat.card H.coe.edgeSet = Nat.card H.edgeSet := by
    rw [← H.image_coe_edgeSet_coe]
    exact
      Nat.card_image_of_injective
        (Function.Embedding.sym2Map (Function.Embedding.subtype H.verts)).injective
        H.coe.edgeSet |>.symm
  obtain ⟨v, hv⟩ := hconn.nonempty
  let vH : H.verts := ⟨v, hv⟩
  let K : SimpleGraph V := H.spanningCoe
  let c : K.ConnectedComponent := K.connectedComponentMk v
  have hc_support : c.supp = H.support := by
    ext w
    constructor
    · intro hw
      by_cases hwv : w = v
      · rw [hwv, hsupport]
        exact vH.property
      · have hw_reachable : K.Reachable w v := by
          rw [ConnectedComponent.mem_supp_iff] at hw
          simpa [c] using ConnectedComponent.eq.mp hw
        exact mem_support_of_reachable hwv hw_reachable
    · intro hw
      have hw_verts : w ∈ H.verts := by simpa [hsupport] using hw
      have hw_reachable : K.Reachable w v := by
        exact
          Reachable.map (Subgraph.coeEmbeddingSpanningCoe H).toHom
            (hconn ⟨w, hw_verts⟩ vH)
      rw [ConnectedComponent.mem_supp_iff]
      simpa [c] using ConnectedComponent.sound hw_reachable
  have hc_verts : c.supp = H.verts := hc_support.trans hsupport
  have hc_iso : c.toSimpleGraph ≃g H.coe := by
    refine
      { toEquiv := Equiv.subtypeEquivRight fun x ↦ by
          change x ∈ c.supp ↔ x ∈ H.verts
          simp [hc_verts]
        map_rel_iff' := ?_ }
    intro a b
    change K.Adj a.1 b.1 ↔ H.Adj a.1 b.1
    simp [K]
  have hc_family : IsTreeOrOddUnicyclic c.toSimpleGraph := by
    exact hF c
  rcases hc_family with hc_tree | ⟨_, hc_card, _⟩
  · have htree_H : H.coe.IsTree := (hc_iso.isTree_iff).mp hc_tree
    exact False.elim (hnotTree htree_H)
  · have hcard_component_support : Nat.card ↥c.supp = Nat.card ↥H.support := by
      simp [hc_support]
    have hcard_component_edges : Nat.card c.toSimpleGraph.edgeSet = Nat.card H.edgeSet := by
      calc
        Nat.card c.toSimpleGraph.edgeSet = Nat.card H.coe.edgeSet :=
          Nat.card_congr (Iso.mapEdgeSet hc_iso)
        _ = Nat.card H.edgeSet := hcoe_edge_card
    calc
      Nat.card ↥H.support = Nat.card ↥c.supp := hcard_component_support.symm
      _ = Nat.card c.toSimpleGraph.edgeSet := hc_card.symm
      _ = Nat.card H.edgeSet := hcard_component_edges
      _ = Nat.card ↥F := hedge_card

/-- For an incidence-independent edge family generating a connected subgraph whose coerced graph
is not a tree, every support-to-family column indexing gives the integer incidence determinant
`2` or `-2`. -/
theorem det_edgeFamilyIncidenceSubmatrix_eq_two_or_neg_two (G : SimpleGraph V) [Finite V]
    [DecidableEq V] [DecidableRel G.Adj] (F : Set G.edgeSet)
    (hF : IsIncidenceIndependentEdgeFamily G F)
    (hconn : (edgeFamilySubgraph G F).Connected)
    (hnotTree : ¬ (edgeFamilySubgraph G F).coe.IsTree)
    (e : ↥((edgeFamilySubgraph G F).support) ≃ ↥F) :
    by
      classical
      -- The determinant uses this finite enumeration of the support rows.
      let _ : Fintype ↥((edgeFamilySubgraph G F).support) := Fintype.ofFinite _
      let _ : Fintype ↥F := Fintype.ofFinite _
      exact (((edgeFamilyIncidenceSubmatrix G ℤ F).submatrix id e).det = 2) ∨
        (((edgeFamilyIncidenceSubmatrix G ℤ F).submatrix id e).det = -2) := by
    classical
    -- Use the same support enumeration as in the conclusion for determinant transport.
    let _ : Fintype ↥((edgeFamilySubgraph G F).support) := Fintype.ofFinite _
    let _ : Fintype V := Fintype.ofFinite V
    let H : G.Subgraph := edgeFamilySubgraph G F
    let K : SimpleGraph V := H.spanningCoe
    have hspanning : H.IsSpanning := by
      intro v
      simp [H, edgeFamilySubgraph]
    have hsupport : H.support = Set.univ := by
      calc
        H.support = H.verts := support_eq_verts_of_connected_not_isTree
          (by simpa [H] using hconn) (by simpa [H] using hnotTree)
        _ = Set.univ := hspanning.verts_eq_univ
    let ρ : V ≃ ↥H.support :=
      (Equiv.Set.univ V).symm.trans (Set.equivOfEq hsupport.symm)
    let σ : V ≃ K.edgeSet := (ρ.trans e).trans (edgeFamilySubgraph_edgeEquiv G F)
    have hmatrix :
        ((((edgeFamilyIncidenceSubmatrix G ℤ F).submatrix id e).submatrix ρ ρ)) =
          ((K.edgeIncMatrix ℤ).submatrix id σ) := by
      -- After replacing the support rows by all vertices and composing the column equivalences,
      -- both sides are literally the same incidence entry.
      rw [edgeFamilyIncidenceSubmatrix_eq_reindex (G := G) (R := ℤ)
        (F := F)]
      ext i j
      simp [H, K, ρ, σ, Matrix.submatrix_apply]
    have hdet_transport :
        ((edgeFamilyIncidenceSubmatrix G ℤ F).submatrix id e).det =
          ((K.edgeIncMatrix ℤ).submatrix id σ).det := by
      -- Reindexing rows and columns along the same equivalence preserves the determinant.
      have hdet :=
        Matrix.det_submatrix_equiv_self ρ ((edgeFamilyIncidenceSubmatrix G ℤ F).submatrix id e)
      rw [hmatrix] at hdet
      exact hdet.symm
    let κ : K ≃g H.coe := H.spanningCoeEquivCoeOfSpanning hspanning
    have hconnK : K.Connected := by
      -- The spanning graph `K` is the same connected graph as the connected subgraph `H`.
      simpa [K] using (κ.connected_iff).2 hconn
    have hcardVK : Nat.card V = Nat.card ↥F := by
      calc
        Nat.card V = Nat.card ↥H.support := Nat.card_congr ρ
        _ = Nat.card ↥F :=
          card_support_eq_card_edgeFamily_of_connected_not_isTree G F hF hconn hnotTree
    have hcardK : Nat.card K.edgeSet = Nat.card V := by
      calc
        Nat.card K.edgeSet = Nat.card ↥F := by
          simpa only [K, H, Subgraph.edgeSet_spanningCoe] using
            edgeFamilySubgraph_card_edgeSet_eq_card_family G F
        _ = Nat.card V := hcardVK.symm
    have hfamilyK : ∀ c : K.ConnectedComponent, IsTreeOrOddUnicyclic c.toSimpleGraph := by
      exact hF
    have hbipCountEq :
        Nat.card K.edgeSet =
          Nat.card V - Nat.card {c : K.ConnectedComponent // c.toSimpleGraph.IsBipartite} := by
      exact
        (card_edges_eq_vertices_sub_bip_components_iff
          (H := K)).2 hfamilyK
    have hbipCountZero :
        Nat.card {c : K.ConnectedComponent // c.toSimpleGraph.IsBipartite} = 0 := by
      have hvpos : 0 < Nat.card V := Nat.card_pos_iff.mpr ⟨hconnK.nonempty, inferInstance⟩
      omega
    have hnonK : ¬ K.IsBipartite := by
      intro hbiK
      obtain ⟨v⟩ := hconnK.nonempty
      have hcomponentBi : (K.connectedComponentMk v).toSimpleGraph.IsBipartite := by
        exact SimpleGraph.Colorable.of_hom (K.connectedComponentMk v).toSimpleGraph_hom hbiK
      have hpos :
          0 < Nat.card {c : K.ConnectedComponent // c.toSimpleGraph.IsBipartite} := by
        exact Nat.card_pos_iff.mpr ⟨⟨⟨K.connectedComponentMk v, hcomponentBi⟩⟩, inferInstance⟩
      omega
    -- The remaining determinant computation is exactly the connected odd-unicyclic core theorem.
    rcases edgeIncMatrix_det_eq_two_or_neg_two_of_odd_unicyclic (H := K) hconnK hcardK hnonK σ with
      hdetK | hdetK
    · left
      simpa using hdet_transport.trans hdetK
    · right
      simpa using hdet_transport.trans hdetK

end SimpleGraph

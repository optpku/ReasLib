/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.SimpleGraph.EdgeLabeling
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import ReasLib.Combinatorics.SimpleGraph.IncidenceFamily
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
import ReasLib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Tactic.FinCases

/-!
# Edge covers and edge-disjoint packings

An edge cover is a subgraph whose edges meet every vertex of the ambient graph.
Among matchings, the edge covers are precisely the perfect matchings. A
matching can be extended to an edge cover by choosing an incident edge for
each unmatched vertex when the ambient graph has no isolated vertices.

Every independent set has cardinality at most that of any edge cover. In a
finite bipartite graph, a maximum independent set and a minimum edge cover
have the same size. The triangle gives a strict inequality outside the
bipartite case. A packing of pairwise edge-disjoint edge covers has size at
most the minimum degree, and an edge labeling whose classes all cover the
vertices yields such a packing.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.12.
-/

public section

noncomputable section

universe u

namespace SimpleGraph

variable {V : Type u}

variable {G : SimpleGraph V}

/-- A subgraph of `G` is an edge cover when every vertex of `G` is incident to one of its edges. -/
@[expose] def Subgraph.IsEdgeCover (H : G.Subgraph) : Prop :=
  H.support = Set.univ

/-- A matching subgraph is an edge cover if and only if it is a perfect matching. -/
lemma Subgraph.IsMatching.isEdgeCover_iff_isPerfectMatching {H : G.Subgraph} (hH : H.IsMatching) :
    H.IsEdgeCover ↔ H.IsPerfectMatching := by
  constructor
  · intro h
    exact ⟨hH, by
      simpa [Subgraph.IsEdgeCover, Subgraph.isSpanning_iff, hH.support_eq_verts] using h⟩
  · intro h
    simpa [Subgraph.IsEdgeCover, hH.support_eq_verts] using h.2.verts_eq_univ

/-- A finite family of pairwise edge-disjoint edge-cover subgraphs of `G`. -/
@[expose] def IsEdgeCoverPacking (G : SimpleGraph V) (F : Finset G.Subgraph) : Prop :=
  (∀ H ∈ F, H.IsEdgeCover) ∧
    (↑F : Set G.Subgraph).Pairwise (fun H H' ↦ Disjoint H.edgeSet H'.edgeSet)

/-- The supremum of sizes of finite packings of pairwise edge-disjoint edge covers of `G`. -/
@[expose] def edgeCoverPackingNumber [Finite V] (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ F : Finset G.Subgraph, IsEdgeCoverPacking G F ∧ F.card = k}

namespace Subgraph

/-- In a finite graph, an edge cover has minimum cardinality when no other edge cover of `G` uses
fewer edges. -/
@[mk_iff]
structure IsMinimumCardinalityEdgeCover [Finite V] (H : G.Subgraph) : Prop where
  /-- The subgraph covers every vertex of the ambient graph. -/
  isEdgeCover : H.IsEdgeCover
  /-- The subgraph uses at most as many edges as every edge cover of the ambient graph. -/
  minimum (H' : G.Subgraph) (_ : H'.IsEdgeCover) : H.edgeSet.ncard ≤ H'.edgeSet.ncard

/-- A subgraph is a minimum-cardinality edge cover exactly when it covers every vertex and
uses at most as many edges as any other edge cover. -/
add_decl_doc isMinimumCardinalityEdgeCover_iff

/-- An edge cover of a finite graph has minimum cardinality if its edge set has cardinality at most
that of every edge cover of the graph. -/
def IsMinimumCardinalityEdgeCover.ofMinimality [Finite V] {H : G.Subgraph}
    (hCover : H.IsEdgeCover)
    (hMinimum : ∀ H' : G.Subgraph, H'.IsEdgeCover → H.edgeSet.ncard ≤ H'.edgeSet.ncard) :
    H.IsMinimumCardinalityEdgeCover :=
  ⟨hCover, hMinimum⟩

/-- Every edge cover leaves no vertex isolated in the ambient graph. -/
lemma IsEdgeCover.exists_adj {H : G.Subgraph} (hH : H.IsEdgeCover) (v : V) :
    ∃ w : V, G.Adj v w := by
  have hv : v ∈ H.support := by
    rw [hH]
    simp
  rw [Subgraph.mem_support] at hv
  rcases hv with ⟨w, hvw⟩
  exact ⟨w, H.adj_sub hvw⟩

/-- Completing a matching by adjoining an incident edge for every uncovered vertex produces an
edge cover. -/
lemma IsMatching.isEdgeCover_of_completion {M C : G.Subgraph} (hM : M.IsMatching)
    {f : {v // v ∉ M.verts} → G.edgeSet}
    (hincident : ∀ u, (u : V) ∈ ((f u : G.edgeSet) : Sym2 V))
    (hC : C.edgeSet = M.edgeSet ∪ Set.range fun u ↦ ((f u : G.edgeSet) : Sym2 V)) :
    C.IsEdgeCover := by
  rw [SimpleGraph.Subgraph.IsEdgeCover]
  apply Set.eq_univ_of_forall
  intro v
  rw [SimpleGraph.Subgraph.mem_support]
  by_cases hv : v ∈ M.verts
  · obtain ⟨w, hvw, -⟩ := hM hv
    refine ⟨w, ?_⟩
    apply (SimpleGraph.Subgraph.mem_edgeSet).mp
    rw [hC]
    exact Or.inl <| (SimpleGraph.Subgraph.mem_edgeSet).2 hvw
  · let u : {v // v ∉ M.verts} := ⟨v, hv⟩
    let w := Sym2.Mem.other (hincident u)
    refine ⟨w, ?_⟩
    apply (SimpleGraph.Subgraph.mem_edgeSet).mp
    rw [hC]
    refine Or.inr ?_
    exact ⟨u, (Sym2.other_spec (hincident u)).symm⟩

end Subgraph

/-- An edge family generates an edge cover exactly when every vertex is incident to one of its edges. -/
lemma edgeFamilySubgraph_isEdgeCover_iff_forall (F : Set G.edgeSet) :
    (edgeFamilySubgraph G F).IsEdgeCover ↔
      ∀ v : V, ∃ e ∈ F, v ∈ (e : Sym2 V) := by
  constructor
  · intro hF v
    have hv : v ∈ (edgeFamilySubgraph G F).support := by
      rw [hF]
      simp
    rw [Subgraph.mem_support] at hv
    rcases hv with ⟨w, hvw⟩
    have hmem : s(v, w) ∈ (edgeFamilySubgraph G F).edgeSet :=
      (Subgraph.mem_edgeSet).2 hvw
    rw [edgeFamilySubgraph_edgeSet G F] at hmem
    rcases hmem with ⟨e, heF, heq⟩
    exact ⟨e, heF, by simp [heq]⟩
  · intro hF
    refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
    rw [Subgraph.mem_support]
    rcases hF v with ⟨e, heF, hv⟩
    refine ⟨Sym2.Mem.other hv, ?_⟩
    apply (Subgraph.mem_edgeSet).mp
    rw [edgeFamilySubgraph_edgeSet G F]
    exact ⟨e, heF, (Sym2.other_spec hv).symm⟩

/-- A finite edge family covers `G` exactly when its generated subgraph is an edge cover. -/
lemma edgeFamilySubgraph_isEdgeCover_iff (F : Finset G.edgeSet) :
    (edgeFamilySubgraph G (F : Set G.edgeSet)).IsEdgeCover ↔
      ∀ v : V, ∃ e ∈ F, v ∈ (e : Sym2 V) :=
  edgeFamilySubgraph_isEdgeCover_iff_forall (F : Set G.edgeSet)

private lemma vertexCoverNum_eq_ncard_compl_of_isMaximumIndepSet [Finite V] (S : Finset V)
    (hS : G.IsMaximumIndepSet S) :
    G.vertexCoverNum = (((↑S : Set V)ᶜ).ncard : ℕ∞) := by
  have hCover : G.IsVertexCover ((↑S : Set V)ᶜ) := by
    simpa using hS.isIndepSet
  refine le_antisymm ?_ ?_
  · simpa [ENat.card_eq_coe_natCard] using hCover.vertexCoverNum_le
  · obtain ⟨C, hCcard, hCcover⟩ := SimpleGraph.vertexCoverNum_exists G
    have hCindep : G.IsIndepSet (Cᶜ : Set V) := by
      simpa using
        SimpleGraph.isIndepSet_compl_iff_isVertexCover.2 hCcover
    have hTc : Cᶜ.ncard ≤ S.card := by
      have hFinite : (Cᶜ : Set V).Finite := Set.toFinite _
      rw [Set.ncard_eq_toFinset_card _ hFinite]
      apply hS.maximum
      simpa only [hFinite.coe_toFinset] using hCindep
    have hNat : ((↑S : Set V)ᶜ).ncard ≤ C.ncard := by
      have hAddS : S.card + ((↑S : Set V)ᶜ).ncard = Nat.card V := by
        simpa [Nat.add_comm] using Set.ncard_add_ncard_compl (↑S : Set V)
      have hAddC : C.ncard + Cᶜ.ncard = Nat.card V := by
        simpa [Nat.add_comm] using Set.ncard_add_ncard_compl C
      omega
    have hEncard : (((↑S : Set V)ᶜ).ncard : ℕ∞) ≤ C.encard := by
      have hNatEnat : ((((↑S : Set V)ᶜ).ncard : ℕ∞) ≤ (C.ncard : ℕ∞)) := by
        exact_mod_cast hNat
      simpa using hNatEnat
    simpa [hCcard] using hEncard

private def matchingEdgeFamily (M : G.Subgraph) : Set G.edgeSet :=
  ((↑) : G.edgeSet → Sym2 V) ⁻¹' M.edgeSet

private lemma ncard_matchingEdgeFamily (M : G.Subgraph) :
    (matchingEdgeFamily M).ncard = M.edgeSet.ncard := by
  have hsubset : M.edgeSet ⊆ Set.range ((↑) : G.edgeSet → Sym2 V) := by
    intro e he
    exact ⟨⟨e, M.edgeSet_subset he⟩, rfl⟩
  simpa [matchingEdgeFamily] using
    (Set.ncard_preimage_of_injective_subset_range
      Subtype.val_injective hsubset)

private noncomputable def completionEdge (M : G.Subgraph)
    (hNoIsolated : ∀ v : V, ∃ w : V, G.Adj v w) :
    {v // v ∉ M.verts} → G.edgeSet := fun u ↦
  let w := Classical.choose (hNoIsolated u)
  ⟨s((u : V), w), (G.mem_edgeSet).2 (Classical.choose_spec (hNoIsolated u))⟩

private lemma mem_completionEdge (M : G.Subgraph)
    {hNoIsolated : ∀ v : V, ∃ w : V, G.Adj v w} (u : {v // v ∉ M.verts}) :
    (u : V) ∈ ((completionEdge M hNoIsolated u : G.edgeSet) : Sym2 V) := by
  exact Sym2.mem_mk_left _ _

private def completionEdgeFamily (M : G.Subgraph)
    (hNoIsolated : ∀ v : V, ∃ w : V, G.Adj v w) : Set G.edgeSet :=
  matchingEdgeFamily M ∪
    Set.range (fun u : {v // v ∉ M.verts} ↦ completionEdge M hNoIsolated u)

private lemma completionEdgeFamily_isEdgeCover (M : G.Subgraph) (hM : M.IsMatching)
    (hNoIsolated : ∀ v : V, ∃ w : V, G.Adj v w) :
    (edgeFamilySubgraph G (completionEdgeFamily M hNoIsolated)).IsEdgeCover := by
  apply (edgeFamilySubgraph_isEdgeCover_iff_forall _).2
  intro v
  by_cases hv : v ∈ M.verts
  · obtain ⟨w, hvw, -⟩ := hM hv
    have he : s(v, w) ∈ M.edgeSet := Subgraph.mem_edgeSet.2 hvw
    exact ⟨⟨s(v, w), M.edgeSet_subset he⟩, Or.inl he, Sym2.mem_mk_left v w⟩
  · let u : {v // v ∉ M.verts} := ⟨v, hv⟩
    exact ⟨completionEdge M hNoIsolated u, Or.inr ⟨u, rfl⟩, mem_completionEdge M u⟩

private lemma completionEdgeFamily_ncard_le [Finite V] (M : G.Subgraph) (_hG : G.IsBipartite)
    (hM : M.IsMatching) (hNoIsolated : ∀ v : V, ∃ w : V, G.Adj v w) :
    (completionEdgeFamily M hNoIsolated).ncard ≤ Nat.card V - M.edgeSet.ncard := by
  have hUnion :
      (completionEdgeFamily M hNoIsolated).ncard ≤
        (matchingEdgeFamily M).ncard + (Set.range (completionEdge M hNoIsolated)).ncard := by
    simpa [completionEdgeFamily] using
      Set.ncard_union_le (matchingEdgeFamily M) (Set.range (completionEdge M hNoIsolated))
  have hRange :
      (Set.range (completionEdge M hNoIsolated)).ncard ≤ Nat.card {v // v ∉ M.verts} := by
    have hImage :
        ((completionEdge M hNoIsolated) '' (Set.univ : Set {v // v ∉ M.verts})).ncard ≤
          (Set.univ : Set {v // v ∉ M.verts}).ncard := by
      exact Set.ncard_image_le
    simpa [Set.image_univ, Nat.card_coe_set_eq] using hImage
  have hVerts : M.verts.ncard = 2 * M.edgeSet.ncard :=
    hM.ncard_verts_eq_two_mul_ncard_edgeSet
  have hMatch : (matchingEdgeFamily M).ncard = M.edgeSet.ncard :=
    ncard_matchingEdgeFamily M
  have hStep :
      (matchingEdgeFamily M).ncard + (Set.range (completionEdge M hNoIsolated)).ncard ≤
        M.edgeSet.ncard + Nat.card {v // v ∉ M.verts} := by
    exact add_le_add (by simp [hMatch]) hRange
  have hFinal :
      M.edgeSet.ncard + Nat.card {v // v ∉ M.verts} ≤ Nat.card V - M.edgeSet.ncard := by
    have hFinal' : M.edgeSet.ncard + (M.vertsᶜ).ncard ≤ Nat.card V - M.edgeSet.ncard := by
      have hVertsLe : 2 * M.edgeSet.ncard ≤ Nat.card V := by
        have hVertsLe' : M.verts.ncard ≤ Nat.card V := by
          simpa using Set.ncard_le_ncard M.verts.subset_univ
        rw [← hVerts]
        exact hVertsLe'
      have hEdgeLe : M.edgeSet.ncard ≤ Nat.card V - M.edgeSet.ncard := by
        omega
      rw [Set.ncard_compl, hVerts]
      omega
    change M.edgeSet.ncard + (M.vertsᶜ).ncard ≤ Nat.card V - M.edgeSet.ncard
    exact hFinal'
  calc
    (completionEdgeFamily M hNoIsolated).ncard ≤
        (matchingEdgeFamily M).ncard + (Set.range (completionEdge M hNoIsolated)).ncard := hUnion
    _ ≤ M.edgeSet.ncard + Nat.card {v // v ∉ M.verts} := hStep
    _ ≤ Nat.card V - M.edgeSet.ncard := hFinal

/-- If `S` is a stable set of `G` and `F` is an edge cover of `G`, then
`|S| ≤ |F|`. -/
theorem indepSet_card_le_edgeCover_card (S : Finset V) (F : Finset G.edgeSet)
    (hS : G.IsIndepSet S) (hF : (edgeFamilySubgraph G (F : Set G.edgeSet)).IsEdgeCover) :
    S.card ≤ F.card := by
  classical
  have hF' := (edgeFamilySubgraph_isEdgeCover_iff F).mp hF
  let edgeOf : V → G.edgeSet := fun v ↦ Classical.choose (hF' v)
  have edgeOf_mem : Set.MapsTo edgeOf S F := by
    intro v hv
    exact (Classical.choose_spec (hF' v)).1
  have edgeOf_incident (v : V) : v ∈ ((edgeOf v : G.edgeSet) : Sym2 V) := by
    exact (Classical.choose_spec (hF' v)).2
  have edgeOf_injective : Set.InjOn edgeOf (S : Set V) := by
    intro v hv w hw hEq
    by_contra hne
    -- If two distinct vertices of the independent set chose the same covering edge,
    -- that edge would witness an adjacency inside `S`, contradicting independence.
    have hAdj : G.Adj v w := by
      refine (G.adj_iff_exists_edge).2 ?_
      refine ⟨hne, edgeOf v, (edgeOf v).property, edgeOf_incident v, ?_⟩
      simpa [hEq] using edgeOf_incident w
    exact (hS hv hw hne) hAdj
  -- Inject the independent-set vertices into the covering edges they choose.
  exact Finset.card_le_card_of_injOn edgeOf edgeOf_mem edgeOf_injective

/-- If `S` is a maximum-cardinality stable set of a bipartite graph `G` and
`F` is a minimum-cardinality edge cover of `G`, then `|S| = |F|`. -/
theorem maximumIndepSet_card_eq_minimumEdgeCover_card [Finite V]
    (hG : G.IsBipartite) (S : Finset V) (F : Finset G.edgeSet)
    (hS : G.IsMaximumIndepSet S)
    (hF : (edgeFamilySubgraph G (F : Set G.edgeSet)).IsMinimumCardinalityEdgeCover) :
    S.card = F.card := by
  classical
  have h_le : S.card ≤ F.card :=
    indepSet_card_le_edgeCover_card S F hS.isIndepSet hF.isEdgeCover
  have hNoIsolated : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦
    hF.isEdgeCover.exists_adj v
  obtain ⟨M, hM⟩ : ∃ M : G.Subgraph, M.IsMaximumCardinalityMatching :=
    Subgraph.exists_isMaximumCardinalityMatching
  have hCandidateCover :
      (edgeFamilySubgraph G (completionEdgeFamily M hNoIsolated)).IsEdgeCover :=
    completionEdgeFamily_isEdgeCover M hM.isMatching hNoIsolated
  have hF_le_candidate :
      F.card ≤ (edgeFamilySubgraph G (completionEdgeFamily M hNoIsolated)).edgeSet.ncard := by
    rw [← edgeFamilySubgraph_edgeSet_ncard_finset F]
    exact hF.minimum _ hCandidateCover
  have hCandidateCard :
      (edgeFamilySubgraph G (completionEdgeFamily M hNoIsolated)).edgeSet.ncard =
        (completionEdgeFamily M hNoIsolated).ncard := by
    simpa only [Nat.card_coe_set_eq] using
      edgeFamilySubgraph_card_edgeSet_eq_card_family G (completionEdgeFamily M hNoIsolated)
  have hVertexCoverNum :
      G.vertexCoverNum = (((↑S : Set V)ᶜ).ncard : ℕ∞) := by
    exact vertexCoverNum_eq_ncard_compl_of_isMaximumIndepSet S hS
  have hMatchingCard :
      M.edgeSet.ncard = Nat.card V - S.card := by
    have hEncard :
        M.edgeSet.encard = (((↑S : Set V)ᶜ).ncard : ℕ∞) := by
      calc
        M.edgeSet.encard = G.vertexCoverNum :=
          hM.encard_edgeSet_eq_vertexCoverNum_of_isBipartite hG
        _ = (((↑S : Set V)ᶜ).ncard : ℕ∞) := hVertexCoverNum
    have hNat : M.edgeSet.ncard = ((↑S : Set V)ᶜ).ncard := by
      have hNatEnat : (M.edgeSet.ncard : ℕ∞) = (((↑S : Set V)ᶜ).ncard : ℕ∞) := by
        rw [(Set.toFinite M.edgeSet).cast_ncard_eq]
        exact hEncard
      exact_mod_cast hNatEnat
    calc
      M.edgeSet.ncard = ((↑S : Set V)ᶜ).ncard := hNat
      _ = Nat.card V - S.card := by simpa using Set.ncard_compl (↑S : Set V)
  have hCandidate_le_S :
      (edgeFamilySubgraph G (completionEdgeFamily M hNoIsolated)).edgeSet.ncard ≤ S.card := by
    rw [hCandidateCard]
    have hFamily : (completionEdgeFamily M hNoIsolated).ncard ≤ Nat.card V - M.edgeSet.ncard :=
      completionEdgeFamily_ncard_le M hG hM.isMatching hNoIsolated
    have hBound : (completionEdgeFamily M hNoIsolated).ncard ≤ S.card := by
      have hGap : Nat.card V - M.edgeSet.ncard = S.card := by
        have hSle : S.card ≤ Nat.card V := by
          simpa using Set.ncard_le_ncard (Set.subset_univ (S : Set V))
        omega
      exact hFamily.trans_eq hGap
    exact hBound
  have h_ge : F.card ≤ S.card := hF_le_candidate.trans hCandidate_le_S
  exact le_antisymm h_le h_ge

/-- The complete graph on three vertices provides a graph whose maximum stable
set has smaller cardinality than a minimum edge cover. -/
theorem completeGraph_fin3_edgeCoverGap :
    ∃ S : Finset (Fin 3),
      (SimpleGraph.completeGraph (Fin 3)).IsMaximumIndepSet S ∧
      ∃ F : Finset (SimpleGraph.completeGraph (Fin 3)).edgeSet,
        (edgeFamilySubgraph
            (SimpleGraph.completeGraph (Fin 3))
            (F : Set _)).IsMinimumCardinalityEdgeCover ∧
          S.card < F.card := by
  let G : SimpleGraph (Fin 3) := SimpleGraph.completeGraph (Fin 3)
  let e01 : G.edgeSet := ⟨s(0, 1), G.mem_edgeSet.2 (by simp [G])⟩
  let e12 : G.edgeSet := ⟨s(1, 2), G.mem_edgeSet.2 (by simp [G])⟩
  classical
  let F : Finset G.edgeSet := {e01, e12}
  have hne : e01 ≠ e12 := by
    intro h
    have he : s((0 : Fin 3), 1) = s(1, 2) := congrArg Subtype.val h
    simp at he
  have hFcard : F.card = 2 := by
    simp [F, hne]
  have hmin :
      (edgeFamilySubgraph G (F : Set G.edgeSet)).IsMinimumCardinalityEdgeCover := by
    refine Subgraph.IsMinimumCardinalityEdgeCover.ofMinimality ?_ ?_
    · refine (edgeFamilySubgraph_isEdgeCover_iff F).2 ?_
      intro v
      fin_cases v
      · refine ⟨e01, ?_, by simp [e01]⟩
        change e01 ∈ ({e01, e12} : Finset G.edgeSet)
        simp
      · refine ⟨e01, ?_, by simp [e01]⟩
        change e01 ∈ ({e01, e12} : Finset G.edgeSet)
        simp
      · refine ⟨e12, ?_, by simp [e12]⟩
        change e12 ∈ ({e01, e12} : Finset G.edgeSet)
        simp
    · intro H' hH'
      rw [edgeFamilySubgraph_edgeSet_ncard_finset F, hFcard]
      have hincident (v : Fin 3) : ∃ e ∈ H'.edgeSet, v ∈ (e : Sym2 (Fin 3)) := by
        have hv : v ∈ H'.support := by
          rw [hH']
          simp
        rw [Subgraph.mem_support] at hv
        rcases hv with ⟨w, hvw⟩
        exact ⟨s(v, w), Subgraph.mem_edgeSet.2 hvw, by simp⟩
      obtain ⟨e0, he0, hv0⟩ := hincident 0
      obtain ⟨e1, he1, hv1⟩ := hincident 1
      obtain ⟨e2, he2, hv2⟩ := hincident 2
      by_contra hlt
      have hle1 : H'.edgeSet.ncard ≤ 1 := Nat.lt_succ_iff.mp (lt_of_not_ge hlt)
      rw [Set.ncard_le_one_iff] at hle1
      have hsingle : ∀ {a b}, a ∈ H'.edgeSet → b ∈ H'.edgeSet → a = b := hle1
      have h01 : e0 = s(0, 1) := by
        refine (Sym2.mem_and_mem_iff (show (0 : Fin 3) ≠ 1 by decide)).mp ?_
        exact ⟨hv0, hsingle he0 he1 ▸ hv1⟩
      have hv2' : (2 : Fin 3) ∈ e0 := hsingle he0 he2 ▸ hv2
      have : ¬ (2 : Fin 3) ∈ e0 := by
        simp [h01]
      exact this hv2'
  have hlt : ({0} : Finset (Fin 3)).card < F.card := by
    rw [hFcard]
    simp
  refine ⟨({0} : Finset (Fin 3)), ?_⟩
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro v hv w hw hne
      have hv0 : v = 0 := by simpa using hv
      have hw0 : w = 0 := by simpa using hw
      exact (hne (hv0.trans hw0.symm)).elim
    · intro T hT
      have hcard : T.card ≤ 1 := Finset.card_le_one_iff.mpr fun {a b} ha hb ↦ by
        by_contra hne
        exact (hT ha hb hne <| by simpa [G] using (SimpleGraph.top_adj a b).2 hne).elim
      simpa using hcard
  · refine ⟨F, ?_, ?_⟩
    · exact hmin
    · exact hlt

variable [Fintype V] [DecidableRel G.Adj]

/-- Every packing of pairwise edge-disjoint edge-covers has cardinality
at most the minimum degree, because each packed cover must use a distinct edge at a fixed vertex. -/
lemma IsEdgeCoverPacking.card_le_minDegree
    [Nonempty V] (F : Finset G.Subgraph) (hF : IsEdgeCoverPacking G F) :
    F.card ≤ G.minDegree := by
  classical
  rcases hF with ⟨hEdgeCover, hDisjoint⟩
  rcases G.exists_minimal_degree_vertex with ⟨v, hv⟩
  have cover_meets_vertex :
      ∀ H : {H // H ∈ F}, ∃ w : G.neighborSet v, H.1.Adj v (w : V) := by
    intro H
    -- An edge-cover must hit every vertex, in particular the chosen vertex `v`.
    have hvSupport : v ∈ H.1.support := by
      rw [hEdgeCover _ H.2]
      simp
    rcases (show ∃ w, H.1.Adj v w from hvSupport) with ⟨w, hw⟩
    exact ⟨⟨w, H.1.adj_sub hw⟩, hw⟩
  let neighborOfCover : {H // H ∈ F} → G.neighborSet v :=
    fun H ↦ Classical.choose (cover_meets_vertex H)
  have neighborOfCover_adj :
      ∀ H : {H // H ∈ F}, H.1.Adj v (neighborOfCover H : V) :=
    fun H ↦ (Classical.choose_spec (cover_meets_vertex H))
  have neighborOfCover_injective : Function.Injective neighborOfCover := by
    intro H₁ H₂ hEq
    by_cases hHH : H₁.1 = H₂.1
    · exact Subtype.ext hHH
    · -- Distinct packed covers cannot share the same chosen incident edge at `v`.
      have hEdge₁ :
          s(v, (neighborOfCover H₁ : V)) ∈ H₁.1.edgeSet :=
        Subgraph.mem_edgeSet.2 (neighborOfCover_adj H₁)
      have hEdge₂ :
          s(v, (neighborOfCover H₁ : V)) ∈ H₂.1.edgeSet := by
        simpa [hEq] using
          Subgraph.mem_edgeSet.2 (neighborOfCover_adj H₂)
      have hSep :
          Disjoint H₁.1.edgeSet H₂.1.edgeSet :=
        hDisjoint H₁.2 H₂.2 hHH
      rw [Set.disjoint_left] at hSep
      exact False.elim (hSep hEdge₁ hEdge₂)
  have hCard :
      F.card ≤ Fintype.card (G.neighborSet v) := by
    simpa [Finset.card_attach] using
      (Finset.card_le_card_of_injOn neighborOfCover
        (fun H _ ↦ by simp)
        (by
          intro H₁ _ H₂ _ hEq
          exact neighborOfCover_injective hEq) :
        F.attach.card ≤ (Finset.univ : Finset (G.neighborSet v)).card)
  -- Injecting the packed covers into the neighbors of `v` bounds the packing size by `degree v`.
  calc
    F.card ≤ Fintype.card (G.neighborSet v) := hCard
    _ = G.degree v := by rw [card_neighborSet_eq_degree]
    _ = G.minDegree := hv.symm

open scoped Classical in
/-- Once every label class is an edge cover, the family of label
subgraphs forms a packing whose cardinality is the number of labels. -/
lemma EdgeLabeling.isEdgeCoverPacking_image
    {k : ℕ} [Nonempty V] (C : G.EdgeLabeling (Fin k))
    (hcover : ∀ c, (C.labelSubgraph c).IsEdgeCover) :
    IsEdgeCoverPacking G (Finset.univ.image (fun c => C.labelSubgraph c)) ∧
      (Finset.univ.image (fun c => C.labelSubgraph c)).card = k := by
  classical
  let F : Finset G.Subgraph := Finset.univ.image (fun c => C.labelSubgraph c)
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro H hH
      -- Every member of the image family is one of the declared edge-cover color classes.
      rcases Finset.mem_image.1 hH with ⟨c, -, rfl⟩
      exact hcover c
    · intro H hH H' hH' hne
      -- Distinct members come from distinct colors, hence their edge sets are disjoint.
      rcases Finset.mem_image.1 hH with ⟨c, -, rfl⟩
      rcases Finset.mem_image.1 hH' with ⟨d, -, rfl⟩
      by_cases hcd : c = d
      · subst hcd
        exact False.elim (hne rfl)
      · exact C.labelSubgraph_edgeSet_disjoint hcd
  · have hInj : Function.Injective (fun c : Fin k ↦ C.labelSubgraph c) := by
      intro c d hEq
      by_contra hcd
      let v : V := Classical.choice ‹Nonempty V›
      have hvSupport : v ∈ (C.labelSubgraph c).support := by
        rw [hcover c]
        simp
      rw [Subgraph.mem_support] at hvSupport
      rcases hvSupport with ⟨w, hvw⟩
      have hmem_c : s(v, w) ∈ (C.labelSubgraph c).edgeSet := Subgraph.mem_edgeSet.2 hvw
      have hmem_d : s(v, w) ∈ (C.labelSubgraph d).edgeSet := by
        simpa [hEq] using hmem_c
      have hdisj :
          Disjoint (C.labelSubgraph c).edgeSet (C.labelSubgraph d).edgeSet :=
        C.labelSubgraph_edgeSet_disjoint hcd
      exact Set.disjoint_left.1 hdisj hmem_c hmem_d
    -- Equality of two color classes would contradict disjointness once a support witness is
    -- extracted from the edge-cover property.
    simpa [F] using
      (Finset.card_image_of_injective (s := (Finset.univ : Finset (Fin k)))
        (f := fun c : Fin k ↦ C.labelSubgraph c) hInj)

end SimpleGraph

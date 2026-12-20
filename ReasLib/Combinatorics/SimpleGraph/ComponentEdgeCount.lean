/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Edge counts by connected component

The vertices and edges of a finite graph can be counted by summing over its
connected components. A connected bipartite graph on `n` vertices has at
least `n - 1` edges, while a connected nonbipartite graph has at least `n`.

The global lower bound is the vertex count minus the number of bipartite
components. Equality holds exactly when every component is a tree or is
odd unicyclic. The latter case is expressed by connectedness, nonbipartiteness,
and equality of the edge and vertex counts.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 4.
-/

public section

universe u

namespace SimpleGraph

variable {V : Type u}

/-- A finite graph is a tree or odd unicyclic if it is a tree, or if it is connected,
non-bipartite, and has as many edges as vertices. -/
@[expose] def IsTreeOrOddUnicyclic (H : SimpleGraph V) [Finite V] : Prop :=
  H.IsTree ∨ (H.Connected ∧ Nat.card H.edgeSet = Nat.card V ∧ ¬ H.IsBipartite)

/-- The edges whose first endpoint lies in a connected component are equivalent to
the edges of the graph induced by that component. The forward map restricts both endpoints,
and the inverse forgets the component subtype. -/
@[expose] noncomputable def componentEdgeFiberEquiv (H : SimpleGraph V)
    (c : H.ConnectedComponent) :
    {e : H.edgeSet // H.connectedComponentMk e.1.out.1 = c} ≃ c.toSimpleGraph.edgeSet := by
  let toComponent :
      {e : H.edgeSet // H.connectedComponentMk e.1.out.1 = c} → c.toSimpleGraph.edgeSet := by
    intro e
    let e₀ : H.edgeSet := e.1
    let v : V := e₀.1.out.1
    let w : V := e₀.1.out.2
    have hvw : H.Adj v w := by
      exact H.mem_edgeSet.mp (by simpa [v, w, e₀.1.out_eq] using e₀.2)
    have hv : v ∈ c.supp := by
      exact (ConnectedComponent.mem_supp_iff c v).2 (by simpa [e₀, v] using e.2)
    have hw : w ∈ c.supp := c.mem_supp_of_adj_mem_supp hv hvw
    exact ⟨s(⟨v, hv⟩, ⟨w, hw⟩), (c.toSimpleGraph_adj hv hw).2 hvw⟩
  let toAmbient :
      c.toSimpleGraph.edgeSet → {e : H.edgeSet // H.connectedComponentMk e.1.out.1 = c} := by
    intro e
    let v : c.supp := e.1.out.1
    let w : c.supp := e.1.out.2
    have hvw : c.toSimpleGraph.Adj v w := by
      exact c.toSimpleGraph.mem_edgeSet.mp (by simpa [v, w, e.1.out_eq] using e.2)
    let q : Sym2 V := s(v.1, w.1)
    refine ⟨⟨q, (c.toSimpleGraph_adj v.2 w.2).1 hvw⟩, ?_⟩
    have hout_mem : q.out.1 ∈ q := by
      simpa using Sym2.out_fst_mem q
    have h_endpoint : q.out.1 = v.1 ∨ q.out.1 = w.1 := by
      simpa [q] using (Sym2.mem_iff.mp hout_mem)
    have hq : q.out.1 ∈ c.supp := by
      rcases h_endpoint with hqv | hqw
      · simpa [hqv] using v.2
      · simpa [hqw] using w.2
    exact (ConnectedComponent.mem_supp_iff c q.out.1).1 hq
  refine ⟨toComponent, toAmbient, ?_, ?_⟩
  · intro e
    apply Subtype.ext
    apply Subtype.ext
    let q : Sym2 c.supp := (toComponent e).val
    change s(q.out.1.val, q.out.2.val) = e.1.1
    calc
      s(q.out.1.val, q.out.2.val) = Sym2.map Subtype.val q :=
        congrArg (Sym2.map Subtype.val) q.out_eq
      _ = e.1.1 := e.1.1.out_eq
  · intro e
    apply Subtype.ext
    apply Sym2.map.injective (f := (Subtype.val : c.supp → V)) Subtype.val_injective
    let q : Sym2 V := s(e.1.out.1.val, e.1.out.2.val)
    change s(q.out.1, q.out.2) = Sym2.map Subtype.val e.1
    calc
      s(q.out.1, q.out.2) = q := q.out_eq
      _ = Sym2.map Subtype.val e.1 := congrArg (Sym2.map Subtype.val) e.1.out_eq

/-- The edge-set cardinality splits as the sum of the edge-set
cardinalities of the connected components. -/
lemma card_edgeSet_eq_sum_card_componentEdgeSet (H : SimpleGraph V) [Finite V]
    [Fintype H.ConnectedComponent] :
    Nat.card H.edgeSet = ∑ c : H.ConnectedComponent, Nat.card c.toSimpleGraph.edgeSet := by
  classical
  let edgeComponent : H.edgeSet → H.ConnectedComponent := fun e ↦
    H.connectedComponentMk e.1.out.1
  -- Count edges by first recording the connected component containing one endpoint.
  calc
    Nat.card H.edgeSet =
        Nat.card (Σ c : H.ConnectedComponent, {e : H.edgeSet // edgeComponent e = c}) := by
          simpa [edgeComponent] using
            (Nat.card_congr (Equiv.sigmaFiberEquiv edgeComponent)).symm
    _ = ∑ c : H.ConnectedComponent, Nat.card {e : H.edgeSet // edgeComponent e = c} := by
          rw [Nat.card_sigma]
    _ = ∑ c : H.ConnectedComponent, Nat.card c.toSimpleGraph.edgeSet := by
          refine Finset.sum_congr rfl ?_
          intro c hc
          exact Nat.card_congr (H.componentEdgeFiberEquiv c)

/-- A connected graph contributes at least `|V|-1` edges if it
is bipartite, and at least `|V|` edges otherwise. -/
lemma Connected.card_vertices_le_card_edges_add_bip_indicator {W : Type*}
    (K : SimpleGraph W) [Finite W] [Decidable K.IsBipartite] (hconn : K.Connected) :
    Nat.card W ≤ Nat.card K.edgeSet + (if K.IsBipartite then 1 else 0) := by
  classical
  by_cases hbi : K.IsBipartite
  · -- In the bipartite case the standard tree lower bound is exactly the needed inequality.
    simpa [hbi] using hconn.card_vert_le_card_edgeSet_add_one
  · have hle : Nat.card W ≤ Nat.card K.edgeSet + 1 := hconn.card_vert_le_card_edgeSet_add_one
    have hne : Nat.card W ≠ Nat.card K.edgeSet + 1 := by
      intro hEq
      have htree : K.IsTree := by
        rw [K.isTree_iff_connected_and_card]
        exact ⟨hconn, hEq.symm⟩
      exact hbi htree.isBipartite

    have hlt : Nat.card W < Nat.card K.edgeSet + 1 := lt_of_le_of_ne hle hne
    simpa [hbi] using Nat.lt_succ_iff.mp hlt

/-- For a connected graph, attaining the minimum possible edge
count is equivalent to being a tree or a connected odd-unicyclic graph. -/
lemma Connected.edge_count_eq_min_iff_tree_or_odd_unicyclic {W : Type*}
    (K : SimpleGraph W) [Finite W] [Decidable K.IsBipartite] (hconn : K.Connected) :
    Nat.card K.edgeSet + (if K.IsBipartite then 1 else 0) = Nat.card W ↔
      IsTreeOrOddUnicyclic K := by
  classical
  by_cases hbi : K.IsBipartite
  · -- In the bipartite case the extremal equality is exactly the tree count.
    rw [show IsTreeOrOddUnicyclic K ↔ K.IsTree by
      constructor
      · intro h
        rcases h with htree | ⟨-, -, hnon⟩
        · exact htree
        · exact False.elim (hnon hbi)
      · intro htree
        exact Or.inl htree]
    simp [hbi, K.isTree_iff_connected_and_card, hconn]
  · -- In the non-bipartite case the tree branch is impossible, so only `|E| = |V|` remains.
    rw [show IsTreeOrOddUnicyclic K ↔
        (K.Connected ∧ Nat.card K.edgeSet = Nat.card W ∧ ¬ K.IsBipartite) by
      constructor
      · intro h
        rcases h with htree | hodd
        · exact False.elim (hbi htree.isBipartite)
        · exact hodd
      · intro hodd
        exact Or.inr hodd]
    simp [hbi, hconn]

/-- Each vertex is equivalent to the pair of its connected component and that same vertex
in the component's support. The inverse forgets the component. -/
@[expose] noncomputable def vertsEquivSigmaConnectedComponent (H : SimpleGraph V) :
    V ≃ Σ c : H.ConnectedComponent, c.supp :=
  (Equiv.sigmaFiberEquiv H.connectedComponentMk).symm

/-- The global extremal edge-count equality is equivalent to
asking each connected component to be a tree or an odd-unicyclic graph. -/
lemma card_edges_add_bip_components_eq_vertices_iff
    (H : SimpleGraph V) [Finite V] :
    Nat.card H.edgeSet + Nat.card {c : H.ConnectedComponent // c.toSimpleGraph.IsBipartite} =
        Nat.card V ↔
      ∀ c : H.ConnectedComponent, IsTreeOrOddUnicyclic c.toSimpleGraph := by
  classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let bipSum : H.ConnectedComponent → ℕ := fun c ↦ if c.toSimpleGraph.IsBipartite then 1 else 0
  have hverts :
      Nat.card V = ∑ c : H.ConnectedComponent, Nat.card ↥c.supp := by
    calc
      Nat.card V = Nat.card (Σ c : H.ConnectedComponent, c.supp) :=
        Nat.card_congr (vertsEquivSigmaConnectedComponent H)
      _ = ∑ c : H.ConnectedComponent, Nat.card ↥c.supp := Nat.card_sigma
  have hedges :
      Nat.card H.edgeSet = ∑ c : H.ConnectedComponent, Nat.card c.toSimpleGraph.edgeSet := by
    simpa using card_edgeSet_eq_sum_card_componentEdgeSet (H := H)
  have hbip :
      Nat.card {c : H.ConnectedComponent // c.toSimpleGraph.IsBipartite} =
        ∑ c : H.ConnectedComponent, bipSum c := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simpa [bipSum] using
      (Finset.card_filter (p := fun c : H.ConnectedComponent ↦ c.toSimpleGraph.IsBipartite)
        Finset.univ)
  have hcomp_le :
      ∀ c ∈ (Finset.univ : Finset H.ConnectedComponent),
        Nat.card ↥c.supp ≤ Nat.card c.toSimpleGraph.edgeSet + bipSum c := by
    intro c hc
    -- Each connected component satisfies the standard lower bound independently.
    exact Connected.card_vertices_le_card_edges_add_bip_indicator
      (K := c.toSimpleGraph) c.connected_toSimpleGraph
  have hsum :
      Nat.card H.edgeSet + Nat.card {c : H.ConnectedComponent // c.toSimpleGraph.IsBipartite} =
        ∑ c : H.ConnectedComponent, (Nat.card c.toSimpleGraph.edgeSet + bipSum c) := by
    -- Rewrite the two global cardinalities as finite sums over connected components.
    rw [hedges, hbip, Finset.sum_add_distrib]
  constructor
  · intro h
    have hsum_eq :
        ∑ c : H.ConnectedComponent, Nat.card ↥c.supp =
          ∑ c : H.ConnectedComponent, (Nat.card c.toSimpleGraph.edgeSet + bipSum c) := by
      calc
        ∑ c : H.ConnectedComponent, Nat.card ↥c.supp = Nat.card V := hverts.symm
        _ =
            Nat.card H.edgeSet +
              Nat.card {c : H.ConnectedComponent // c.toSimpleGraph.IsBipartite} := h.symm
        _ = ∑ c : H.ConnectedComponent, (Nat.card c.toSimpleGraph.edgeSet + bipSum c) := hsum
    have hcomp_eq :=
      (Finset.sum_eq_sum_iff_of_le
        (s := (Finset.univ : Finset H.ConnectedComponent))
        (f := fun c ↦ Nat.card ↥c.supp)
        (g := fun c ↦ Nat.card c.toSimpleGraph.edgeSet + bipSum c)
        hcomp_le).1 hsum_eq
    intro c
    -- Equality in the global sum forces equality in each connected component.
    exact
      (Connected.edge_count_eq_min_iff_tree_or_odd_unicyclic
        (K := c.toSimpleGraph) c.connected_toSimpleGraph).1
        (hcomp_eq c (Finset.mem_univ c)).symm
  · intro h
    have hcomp_eq :
        ∀ c : H.ConnectedComponent,
          Nat.card c.toSimpleGraph.edgeSet + bipSum c = Nat.card ↥c.supp := by
      intro c
      -- The connected extremal criterion is exactly the previously proved local lemma.
      exact
        (Connected.edge_count_eq_min_iff_tree_or_odd_unicyclic
          (K := c.toSimpleGraph) c.connected_toSimpleGraph).2
          (h c)
    calc
      Nat.card H.edgeSet + Nat.card {c : H.ConnectedComponent // c.toSimpleGraph.IsBipartite}
        = ∑ c : H.ConnectedComponent, (Nat.card c.toSimpleGraph.edgeSet + bipSum c) := hsum
      _ = ∑ c : H.ConnectedComponent, Nat.card ↥c.supp := by
            refine Finset.sum_congr rfl ?_
            intro c hc
            exact hcomp_eq c
      _ = Nat.card V := hverts.symm

/-- The subtraction form of the global extremal edge-count
criterion is equivalent to the tree-or-odd-unicyclic component condition. -/
lemma card_edges_eq_vertices_sub_bip_components_iff
    (H : SimpleGraph V) [Finite V] :
    Nat.card H.edgeSet =
        Nat.card V - Nat.card {c : H.ConnectedComponent // c.toSimpleGraph.IsBipartite} ↔
      ∀ c : H.ConnectedComponent, IsTreeOrOddUnicyclic c.toSimpleGraph := by
  classical
  have hbip_le :
      Nat.card {c : H.ConnectedComponent // c.toSimpleGraph.IsBipartite} ≤ Nat.card V := by
    refine Finite.card_le_of_embedding ⟨fun c ↦ c.1.out, ?_⟩
    intro c d hcd
    change c.1.out = d.1.out at hcd
    have hd_mem : c.1.out ∈ d.1.supp := by
      rw [hcd]
      exact d.1.out_eq
    apply Subtype.ext
    exact ConnectedComponent.eq_of_common_vertex c.1.out_eq hd_mem
  constructor
  · intro h
    have hsub :
        Nat.card V - Nat.card {c : H.ConnectedComponent // c.toSimpleGraph.IsBipartite} =
          Nat.card H.edgeSet := h.symm
    have hadd :
        Nat.card H.edgeSet + Nat.card {c : H.ConnectedComponent // c.toSimpleGraph.IsBipartite} =
          Nat.card V := by
      -- Convert the subtraction statement to the additive form needed for the componentwise proof.
      simpa [Nat.add_comm] using ((tsub_eq_iff_eq_add_of_le hbip_le).1 hsub).symm
    exact
      (card_edges_add_bip_components_eq_vertices_iff
        (H := H)).1 hadd
  · intro h
    have hadd :
        Nat.card H.edgeSet + Nat.card {c : H.ConnectedComponent // c.toSimpleGraph.IsBipartite} =
          Nat.card V :=
      (card_edges_add_bip_components_eq_vertices_iff
        (H := H)).2 h
    have hsub :
        Nat.card V - Nat.card {c : H.ConnectedComponent // c.toSimpleGraph.IsBipartite} =
          Nat.card H.edgeSet := by
      -- Solve the additive equality back for the edge count.
      refine (tsub_eq_iff_eq_add_of_le hbip_le).2 ?_
      simpa [Nat.add_comm] using hadd.symm
    exact hsub.symm

end SimpleGraph

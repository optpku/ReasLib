/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.NetworkFlow
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Undirected support of directed arcs

The support graph of a finite set of arcs is the simple graph obtained by
forgetting their orientations. An undirected cycle in the arc set is a simple
cycle in this graph, and erasing arcs preserves acyclicity.

In an asymmetric digraph, each support edge comes from a unique arc. If a
nonempty arc set has acyclic support, some arc is the only chosen arc incident
to one of its endpoints.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 4.
-/

public section

namespace Digraph

variable {V : Type} (D : Digraph V)

/-- The arcs of a digraph, represented as ordered adjacent vertex pairs. -/
abbrev Arc :=
  { e : V × V // D.Adj e.1 e.2 }

/-- The tail of an arc of `D`. -/
abbrev Arc.tail (e : D.Arc) : V :=
  e.1.1

/-- The head of an arc of `D`. -/
abbrev Arc.head (e : D.Arc) : V :=
  e.1.2

/-- The undirected support graph of a finite set of arcs, obtained by forgetting orientations. -/
noncomputable abbrev supportGraph (F : Finset D.Arc) : SimpleGraph V :=
  (NetworkFlow.arcInducedDigraph (fun e : D.Arc ↦ e.tail) (fun e ↦ e.head) F).toSimpleGraphInclusive

/-- A finite set of arcs contains a cycle when its orientation-forgetting support graph contains a
simple cycle. -/
@[expose] def HasUndirectedCycle (F : Finset D.Arc) : Prop :=
  ∃ u : V, ∃ p : (D.supportGraph F).Walk u u, p.IsCycle

/-- A finite arc family has an undirected cycle exactly when its
support graph is not acyclic. -/
lemma hasUndirectedCycle_iff_not_isAcyclic (F : Finset D.Arc) :
    D.HasUndirectedCycle F ↔ ¬ (D.supportGraph F).IsAcyclic := by
  -- This just unfolds the local definitions of "undirected cycle" and "acyclic".
  simp [HasUndirectedCycle, SimpleGraph.IsAcyclic]

/-- In an asymmetric digraph, every undirected support edge comes from a unique arc of `F`.
The asymmetry hypothesis rules out having both orientations of the same undirected edge. -/
lemma supportGraph_adj_iff_existsUnique_arc
    (hasymm : Std.Asymm D.Adj) {F : Finset D.Arc} {u v : V} :
    (D.supportGraph F).Adj u v ↔
      u ≠ v ∧ ∃! e : D.Arc,
        e ∈ F ∧ ((e.tail = u ∧ e.head = v) ∨ (e.tail = v ∧ e.head = u)) := by
  constructor
  · intro huv
    simp [supportGraph, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at huv
    rcases huv with ⟨huv_ne, huv | huv⟩
    · rw [NetworkFlow.arcInducedDigraph_adj_iff (fun e : D.Arc ↦ e.tail) (fun e ↦ e.head) F u v] at huv
      rcases huv with ⟨e, heF, htail, hhead⟩
      refine ⟨huv_ne, ⟨e, ⟨heF, Or.inl ⟨htail, hhead⟩⟩, ?_⟩⟩
      intro e' he'
      rcases he' with ⟨he'F, (⟨htail', hhead'⟩ | ⟨htail', hhead'⟩)⟩
      · -- Matching the same orientation fixes the arc uniquely by its endpoint pair.
        apply Subtype.ext
        exact Prod.ext (htail'.trans htail.symm) (hhead'.trans hhead.symm)
      · -- The opposite orientation would contradict asymmetry of `D.Adj`.
        have huv' : D.Adj u v := by
          simpa [htail, hhead] using e.2
        have hvu' : D.Adj v u := by
          simpa [htail', hhead'] using e'.2
        exact False.elim ((hasymm.asymm u v huv') hvu')
    · rw [NetworkFlow.arcInducedDigraph_adj_iff (fun e : D.Arc ↦ e.tail) (fun e ↦ e.head) F v u] at huv
      rcases huv with ⟨e, heF, htail, hhead⟩
      refine ⟨huv_ne, ⟨e, ⟨heF, Or.inr ⟨htail, hhead⟩⟩, ?_⟩⟩
      intro e' he'
      rcases he' with ⟨he'F, (⟨htail', hhead'⟩ | ⟨htail', hhead'⟩)⟩
      · -- The opposite orientation again contradicts asymmetry.
        have hvu' : D.Adj v u := by
          simpa [htail, hhead] using e.2
        have huv' : D.Adj u v := by
          simpa [htail', hhead'] using e'.2
        exact False.elim ((hasymm.asymm v u hvu') huv')
      · -- Matching the stored reversed orientation fixes the arc uniquely.
        apply Subtype.ext
        exact Prod.ext (htail'.trans htail.symm) (hhead'.trans hhead.symm)
  · rintro ⟨huv_ne, ⟨e, ⟨heF, hends⟩, _⟩⟩
    simp [supportGraph, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    refine ⟨huv_ne, ?_⟩
    rcases hends with ⟨htail, hhead⟩ | ⟨htail, hhead⟩
    · left
      rw [NetworkFlow.arcInducedDigraph_adj_iff (fun e : D.Arc ↦ e.tail) (fun e ↦ e.head) F u v]
      exact ⟨e, heF, htail, hhead⟩
    · right
      rw [NetworkFlow.arcInducedDigraph_adj_iff (fun e : D.Arc ↦ e.tail) (fun e ↦ e.head) F v u]
      exact ⟨e, heF, htail, hhead⟩

/-- Enlarging the chosen arc family can only enlarge the undirected
support graph. -/
lemma supportGraph_mono {F G : Finset D.Arc} (hFG : F ⊆ G) :
    D.supportGraph F ≤ D.supportGraph G := by
  intro u v huv
  -- Forgetting orientations commutes with passing to a larger arc witness set.
  simp [supportGraph, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at huv ⊢
  rcases huv with ⟨huv_ne, huv | huv⟩
  · refine ⟨huv_ne, Or.inl ?_⟩
    rw [NetworkFlow.arcInducedDigraph_adj_iff (fun a : D.Arc ↦ a.tail) (fun a ↦ a.head) F u v] at huv
    rw [NetworkFlow.arcInducedDigraph_adj_iff (fun a : D.Arc ↦ a.tail) (fun a ↦ a.head) G u v]
    rcases huv with ⟨a, haF, htail, hhead⟩
    exact ⟨a, hFG haF, htail, hhead⟩
  · refine ⟨huv_ne, Or.inr ?_⟩
    rw [NetworkFlow.arcInducedDigraph_adj_iff (fun a : D.Arc ↦ a.tail) (fun a ↦ a.head) F v u] at huv
    rw [NetworkFlow.arcInducedDigraph_adj_iff (fun a : D.Arc ↦ a.tail) (fun a ↦ a.head) G v u]
    rcases huv with ⟨a, haF, htail, hhead⟩
    exact ⟨a, hFG haF, htail, hhead⟩

/-- Erasing an arc can only delete edges from the undirected support graph. -/
lemma supportGraph_erase_le [DecidableEq D.Arc] {F : Finset D.Arc} {e : D.Arc} :
    D.supportGraph (F.erase e) ≤ D.supportGraph F :=
  D.supportGraph_mono (Finset.erase_subset e F)

/-- Acyclicity survives erasing an arc from the support set. -/
lemma supportGraph_isAcyclic_of_erase [DecidableEq D.Arc]
    {F : Finset D.Arc} {e : D.Arc} (hacyc : (D.supportGraph F).IsAcyclic) :
    (D.supportGraph (F.erase e)).IsAcyclic := by
  -- Pass acyclicity through the support-graph inclusion from `F.erase e` into `F`.
  exact hacyc.anti (D.supportGraph_erase_le (F := F) (e := e))

/-- Every arc of `F` contributes its endpoint pair as an edge of the
support graph. -/
lemma supportGraph_adj_of_mem
    (hasymm : Std.Asymm D.Adj) {F : Finset D.Arc} {e : D.Arc} (heF : e ∈ F) :
    (D.supportGraph F).Adj e.tail e.head := by
  have hne : e.tail ≠ e.head := by
    intro htail_head
    have hforward : D.Adj e.tail e.head := by
      simpa using e.2
    have hreverse : D.Adj e.head e.tail := by
      simpa [htail_head] using e.2
    exact (hasymm.asymm _ _ hforward) hreverse
  -- The chosen arc itself witnesses the corresponding undirected support edge.
  refine (D.supportGraph_adj_iff_existsUnique_arc hasymm).2 ?_
  refine ⟨hne, ⟨e, ⟨heF, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩⟩
  intro a ha
  rcases ha with ⟨haF, (⟨htail, hhead⟩ | ⟨htail, hhead⟩)⟩
  · apply Subtype.ext
    exact Prod.ext htail hhead
  · have hforward : D.Adj e.tail e.head := by
      simpa using e.2
    have hreverse : D.Adj e.head e.tail := by
      simpa [htail, hhead] using a.2
    exact False.elim ((hasymm.asymm _ _ hforward) hreverse)

/-- A nonempty acyclic support graph contains an arc incident to a leaf
vertex, so every other chosen arc avoids that vertex. -/
lemma exists_leaf_arc_of_supportGraph_isAcyclic
    (hasymm : Std.Asymm D.Adj) {F : Finset D.Arc}
    (hacyc : (D.supportGraph F).IsAcyclic) (hF : F.Nonempty) :
    ∃ e ∈ F, ∃ v, (e.tail = v ∨ e.head = v) ∧ e.tail ≠ e.head ∧
      (∀ a : D.Arc, a ∈ F → a ≠ e → a.tail ≠ v ∧ a.head ≠ v) := by
  classical
  rcases hF with ⟨e, heF⟩
  have hne : e.tail ≠ e.head := by
    intro htail_head
    have hforward : D.Adj e.tail e.head := by
      simpa using e.2
    have hreverse : D.Adj e.head e.tail := by
      simpa [htail_head] using e.2
    exact (hasymm.asymm _ _ hforward) hreverse
  let T : Finset V := NetworkFlow.circuitVertices (fun a : D.Arc ↦ a.tail) (fun a ↦ a.head) F
  have mem_T (v : V) : v ∈ T ↔ ∃ a ∈ F, a.tail = v ∨ a.head = v :=
    (NetworkFlow.mem_circuitVertices_iff (fun a : D.Arc ↦ a.tail) (fun a ↦ a.head) F v).trans
      (NetworkFlow.mem_circuitVertexSet_iff (fun a : D.Arc ↦ a.tail) (fun a ↦ a.head) F v)
  let H : SimpleGraph ↥T := (D.supportGraph F).induce (↑T : Set V)
  have htailT : e.tail ∈ T := by
    exact (mem_T e.tail).2
      ⟨e, heF, Or.inl rfl⟩
  have hheadT : e.head ∈ T := by
    exact (mem_T e.head).2
      ⟨e, heF, Or.inr rfl⟩
  have hacycH : H.IsAcyclic := by
    -- Restrict to the finitely many vertices touched by `F` so the tree leaf theorem applies.
    simpa [H] using hacyc.induce (↑T : Set V)
  have hadjH : H.Adj ⟨e.tail, htailT⟩ ⟨e.head, hheadT⟩ := by
    simpa [H] using D.supportGraph_adj_of_mem hasymm (F := F) heF
  let c : H.ConnectedComponent := H.connectedComponentMk ⟨e.tail, htailT⟩
  have htailC : (⟨e.tail, htailT⟩ : ↥T) ∈ c.supp := by
    simp [c]
  have hheadC : (⟨e.head, hheadT⟩ : ↥T) ∈ c.supp := by
    exact SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp c htailC hadjH
  have hnontrivial : Nontrivial c.supp := by
    -- The chosen arc gives two distinct vertices in the same connected component.
    refine ⟨⟨⟨e.tail, htailT⟩, htailC⟩, ⟨⟨e.head, hheadT⟩, hheadC⟩, ?_⟩
    intro hEq
    apply hne
    exact congrArg Subtype.val (congrArg Subtype.val hEq)
  have htree : c.toSimpleGraph.IsTree := hacycH.isTree_connectedComponent c
  obtain ⟨v, hvdeg⟩ := @SimpleGraph.IsTree.exists_vert_degree_one_of_nontrivial _ _ _ hnontrivial _ htree
  obtain ⟨w, hvw, huniqueNeighbor⟩ :=
    (SimpleGraph.degree_eq_one_iff_existsUnique_adj (G := c.toSimpleGraph) (v := v)).1 hvdeg
  have hvwG : (D.supportGraph F).Adj v.1.1 w.1.1 := by
    -- Move the leaf-edge adjacency back through the connected-component and induced-graph layers.
    exact SimpleGraph.induce_adj.mp ((c.toSimpleGraph_adj v.2 w.2).mp hvw)
  rcases (D.supportGraph_adj_iff_existsUnique_arc hasymm (F := F) (u := v.1.1) (v := w.1.1)).1
      hvwG with ⟨_, ⟨eLeaf, ⟨heLeafF, hleafEnds⟩, hleafUnique⟩⟩
  have hleafNe : eLeaf.tail ≠ eLeaf.head := by
    intro htail_head
    have hforward : D.Adj eLeaf.tail eLeaf.head := by
      simpa using eLeaf.2
    have hreverse : D.Adj eLeaf.head eLeaf.tail := by
      simpa [htail_head] using eLeaf.2
    exact (hasymm.asymm _ _ hforward) hreverse
  have hincidentUnique :
      ∀ a : D.Arc, a ∈ F → (a.tail = v.1.1 ∨ a.head = v.1.1) → a = eLeaf := by
    intro a haF haIncident
    rcases haIncident with hatail | hahead
    · have hheadT' : a.head ∈ T := by
        exact (mem_T a.head).2
          ⟨a, haF, Or.inr rfl⟩
      have hadjH' : H.Adj v.1 ⟨a.head, hheadT'⟩ := by
        simpa [H, hatail] using D.supportGraph_adj_of_mem hasymm (F := F) haF
      have hheadC' : (⟨a.head, hheadT'⟩ : ↥T) ∈ c.supp := by
        exact SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp c v.2 hadjH'
      let aHeadC : c.supp := ⟨⟨a.head, hheadT'⟩, hheadC'⟩
      have haHeadEq : aHeadC = w := huniqueNeighbor aHeadC ((c.toSimpleGraph_adj v.2 hheadC').mpr hadjH')
      have hheadEq : a.head = w.1.1 := by
        exact congrArg (fun z : c.supp ↦ z.1.1) haHeadEq
      exact hleafUnique a ⟨haF, Or.inl ⟨hatail, hheadEq⟩⟩
    · have htailT' : a.tail ∈ T := by
        exact (mem_T a.tail).2
          ⟨a, haF, Or.inl rfl⟩
      have hadjH' : H.Adj v.1 ⟨a.tail, htailT'⟩ := by
        simpa [H, hahead] using (D.supportGraph_adj_of_mem hasymm (F := F) haF).symm
      have htailC' : (⟨a.tail, htailT'⟩ : ↥T) ∈ c.supp := by
        exact SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp c v.2 hadjH'
      let aTailC : c.supp := ⟨⟨a.tail, htailT'⟩, htailC'⟩
      have haTailEq : aTailC = w := huniqueNeighbor aTailC ((c.toSimpleGraph_adj v.2 htailC').mpr hadjH')
      have htailEq : a.tail = w.1.1 := by
        exact congrArg (fun z : c.supp ↦ z.1.1) haTailEq
      exact hleafUnique a ⟨haF, Or.inr ⟨htailEq, hahead⟩⟩
  refine ⟨eLeaf, heLeafF, v.1.1, ?_, hleafNe, ?_⟩
  · rcases hleafEnds with ⟨htail, _⟩ | ⟨_, hhead⟩
    · exact Or.inl htail
    · exact Or.inr hhead
  · intro a haF haNe
    constructor
    · intro hatail
      exact haNe (hincidentUnique a haF (Or.inl hatail))
    · intro hahead
      exact haNe (hincidentUnique a haF (Or.inr hahead))

end Digraph

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Graphs traced by cycles and paths

`SimpleGraph.IsCycleOrPath` says that a graph's edges are exactly those
traced by a single cycle or a path with distinct endpoints. The ambient
vertex set can include isolated vertices outside the walk, and the edge
set is nonempty. In a finite graph, the subgraph traced by a cycle has as
many vertices and edges as the length of the cycle.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapters 4 and 7.
-/

public section

namespace SimpleGraph

universe u

/-- A graph is a cycle or a path when it is exactly the spanning coercion of the subgraph traced by
some cycle walk, or exactly the spanning coercion of the subgraph traced by some nontrivial path
walk. Vertices outside the walk may be isolated. -/
@[expose] def IsCycleOrPath {V : Type u} (H : SimpleGraph V) : Prop :=
  (∃ v, ∃ p : H.Walk v v, p.IsCycle ∧ p.toSubgraph.spanningCoe = H) ∨
    ∃ u v, u ≠ v ∧ ∃ p : H.Walk u v, p.IsPath ∧ p.toSubgraph.spanningCoe = H

/-- A graph traced by a spanning cycle or a nontrivial spanning path has a nonempty edge set. -/
lemma IsCycleOrPath.edgeSet_nonempty {H : SimpleGraph V} (hH : H.IsCycleOrPath) :
    H.edgeSet.Nonempty := by
  rcases hH with ⟨v, p, hpCycle, hpSpan⟩ | ⟨u, v, huv, p, hpPath, hpSpan⟩
  · rcases SimpleGraph.Walk.not_nil_iff.mp hpCycle.not_nil with ⟨w, hvw, q, hpCons⟩
    refine ⟨s(v, w), ?_⟩
    have hAdjSub : p.toSubgraph.Adj v w := by
      simpa [hpCons] using hvw
    have hAdj : H.Adj v w := by
      have hAdjSpan : p.toSubgraph.spanningCoe.Adj v w := by
        simpa [SimpleGraph.Subgraph.spanningCoe_adj] using hAdjSub
      simpa [hpSpan] using hAdjSpan
    simpa [SimpleGraph.mem_edgeSet] using hAdj
  · have hpNotNil : ¬ p.Nil := p.not_nil_of_ne huv
    rcases SimpleGraph.Walk.not_nil_iff.mp hpNotNil with ⟨w, huw, q, hpCons⟩
    refine ⟨s(u, w), ?_⟩
    have hAdjSub : p.toSubgraph.Adj u w := by
      simpa [hpCons] using huw
    have hAdj : H.Adj u w := by
      have hAdjSpan : p.toSubgraph.spanningCoe.Adj u w := by
        simpa [SimpleGraph.Subgraph.spanningCoe_adj] using hAdjSub
      simpa [hpSpan] using hAdjSpan
    simpa [SimpleGraph.mem_edgeSet] using hAdj

open scoped BigOperators Classical

variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- The cycle subgraph of a cycle walk has as many edges as the walk has
steps. -/
private lemma cycleSubgraph_card_edgeSet_eq_length
    {u : V} {p : G.Walk u u}
    (hpCycle : p.IsCycle) :
    Fintype.card p.toSubgraph.edgeSet = p.length := by
  classical
  have hTrail : p.IsTrail := (SimpleGraph.Walk.isCycle_def (p := p)).1 hpCycle |>.1
  let F : Finset (Sym2 V) := p.edges.toFinset
  have hF : ∀ e : Sym2 V, e ∈ F ↔ e ∈ p.toSubgraph.edgeSet := by
    intro e
    simpa [F] using
      (SimpleGraph.Walk.mem_edges_toSubgraph (p := p) (e := e)).symm
  calc
    Fintype.card p.toSubgraph.edgeSet = F.card := by
      exact Fintype.card_of_finset' F hF
    _ = p.edges.length := by
      exact List.toFinset_card_of_nodup ((Walk.isTrail_def p).1 hTrail)
    _ = p.length := SimpleGraph.Walk.length_edges p

/-- The vertex support of a cycle walk has the same cardinality as its
edge support. -/
lemma Walk.IsCycle.ncard_verts_toSubgraph_eq_card_edgeSet
    {u : V} {p : G.Walk u u}
    (hpCycle : p.IsCycle) :
    p.toSubgraph.verts.ncard = Fintype.card p.toSubgraph.edgeSet := by
  classical
  let T := p.toSubgraph
  have hdeg :
      ∀ v : V, T.spanningCoe.degree v = if v ∈ T.verts then 2 else 0 := by
    intro v
    by_cases hv : v ∈ T.verts
    · have hvSupport : v ∈ p.support :=
        p.mem_verts_toSubgraph.mp hv
      have hNeighborCard : (T.neighborSet v).toFinset.card = 2 := by
        simpa [Set.toFinset_card] using
          (SimpleGraph.Walk.IsCycle.ncard_neighborSet_toSubgraph_eq_two
            (p := p) hpCycle hvSupport)
      have hdegT : T.degree v = 2 := by
        rw [← SimpleGraph.Subgraph.finset_card_neighborSet_eq_degree (G' := T) (v := v)]
        exact hNeighborCard
      calc
        T.spanningCoe.degree v = T.degree v := by
          simpa using (SimpleGraph.Subgraph.degree_spanningCoe (G' := T) v)
        _ = if v ∈ T.verts then 2 else 0 := by simp [hv, hdegT]
    · have hdegT : T.degree v = 0 := SimpleGraph.Subgraph.degree_of_notMem_verts hv
      calc
        T.spanningCoe.degree v = T.degree v := by
          simpa using (SimpleGraph.Subgraph.degree_spanningCoe (G' := T) v)
        _ = if v ∈ T.verts then 2 else 0 := by simp [hv, hdegT]
  have hsumDegrees :
      ∑ v : V, T.spanningCoe.degree v = 2 * Fintype.card T.edgeSet := by
    calc
      ∑ v : V, T.spanningCoe.degree v = 2 * T.spanningCoe.edgeFinset.card := by
        simpa using T.spanningCoe.sum_degrees_eq_twice_card_edges
      _ = 2 * Fintype.card T.edgeSet := by
        simpa using congrArg (fun n : ℕ ↦ 2 * n) T.spanningCoe.edgeFinset_card
  have hsumVerts :
      ∑ v : V, T.spanningCoe.degree v = 2 * Fintype.card T.verts := by
    calc
      ∑ v : V, T.spanningCoe.degree v = ∑ v : V, if v ∈ T.verts then 2 else 0 := by
        refine Finset.sum_congr rfl ?_
        intro v hv
        exact hdeg v
      _ = (Finset.univ.filter fun v : V ↦ v ∈ T.verts).sum (fun _ ↦ (2 : ℕ)) := by
        rw [Finset.sum_filter]
      _ = T.verts.toFinset.card * 2 := by
        simp
      _ = 2 * Fintype.card T.verts := by
        simp [Set.toFinset_card, Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Nat.mul_comm]
  have hsumEdgesNat :
      ∑ v : V, T.spanningCoe.degree v = 2 * Nat.card T.edgeSet := by
    simpa [Nat.card_eq_fintype_card] using hsumDegrees
  have hsumVertsNat :
      ∑ v : V, T.spanningCoe.degree v = 2 * Nat.card T.verts := by
    simpa [Nat.card_eq_fintype_card] using hsumVerts
  have hEq : 2 * Nat.card T.edgeSet = 2 * Nat.card T.verts := by
    rw [← hsumEdgesNat, hsumVertsNat]
  have hcard : Nat.card T.edgeSet = Nat.card T.verts := by
    omega
  calc
    T.verts.ncard = Nat.card T.verts := by
      rw [Nat.card_coe_set_eq]
    _ = Nat.card T.edgeSet := hcard.symm
    _ = T.edgeSet.ncard := by
      rw [Nat.card_coe_set_eq]
    _ = Fintype.card T.edgeSet := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- The vertex support of a cycle walk has cardinality equal to its length. -/
lemma Walk.IsCycle.ncard_verts_toSubgraph_eq_length
    {u : V} {p : G.Walk u u}
    (hpCycle : p.IsCycle) :
    p.toSubgraph.verts.ncard = p.length := by
  -- First identify the support size with the cycle subgraph edge count, then identify the latter
  -- with the trail length.
  calc
    p.toSubgraph.verts.ncard = Fintype.card p.toSubgraph.edgeSet :=
      Walk.IsCycle.ncard_verts_toSubgraph_eq_card_edgeSet (G := G) hpCycle
    _ = p.length :=
      cycleSubgraph_card_edgeSet_eq_length (G := G) hpCycle

end SimpleGraph

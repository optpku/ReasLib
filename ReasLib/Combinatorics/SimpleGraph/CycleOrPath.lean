/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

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

end SimpleGraph

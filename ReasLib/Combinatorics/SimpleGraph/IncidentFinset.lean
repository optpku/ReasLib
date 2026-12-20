/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Finite sets of incident edge coordinates

For a vertex of a finite simple graph, `SimpleGraph.incidentEdgeFinset`
selects its incident edges as a finset of the graph's edge subtype. An
edge coordinate belongs to this finset exactly when the vertex belongs
to its unordered pair of endpoints. This is the index set for summing
edge weights at a vertex.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 7.
-/

open SimpleGraph

noncomputable section

universe u

public section

namespace SimpleGraph

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V}

/-- The finite set of edge coordinates of `G` incident with the vertex `v`. -/
def incidentEdgeFinset (G : SimpleGraph V) (v : V) : Finset G.edgeSet :=
  -- Local instance justification (noncanonical choice): `G.edgeSet` is finite but has no ambient `Fintype` parameter.
  letI : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  Finset.univ.filter fun e ↦ v ∈ (e : Sym2 V)

/-- An edge coordinate belongs to `incidentEdgeFinset G v` exactly when it is incident to `v`. -/
theorem mem_incidentEdgeFinset_iff
    {v : V} {e : G.edgeSet} :
    e ∈ incidentEdgeFinset G v ↔ v ∈ (e : Sym2 V) := by
  simp [incidentEdgeFinset]

end SimpleGraph

end

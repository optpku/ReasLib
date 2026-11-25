module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

@[expose] public section

namespace SimpleGraph

variable {V : Type} (G : SimpleGraph V)

/-- A pair is alpha-critical if it is an edge of `G` and deleting it increases the stability
number by exactly one. -/
def IsAlphaCriticalEdge (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ (G.deleteEdges {e}).indepNum = G.indepNum + 1

/-- The spanning graph on `V` whose edges are exactly the alpha-critical edges of `G`. -/
def alphaCriticalGraph : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | IsAlphaCriticalEdge G e}

/-- The edge set of `alphaCriticalGraph G` is exactly the set of alpha-critical edges of `G`. -/
@[simp] theorem mem_alphaCriticalGraph_edgeSet_iff (e : Sym2 V) :
    e ∈ (alphaCriticalGraph G).edgeSet ↔ IsAlphaCriticalEdge G e := by
  constructor
  · intro he
    rw [alphaCriticalGraph, SimpleGraph.edgeSet_fromEdgeSet] at he
    exact he.1
  · intro he
    rw [alphaCriticalGraph, SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨he, G.not_isDiag_of_mem_edgeSet he.1⟩

end SimpleGraph

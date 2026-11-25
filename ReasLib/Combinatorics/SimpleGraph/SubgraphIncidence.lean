module

public import Mathlib.Combinatorics.SimpleGraph.Subgraph

public section

namespace SimpleGraph.Subgraph

/-- The `0,1` incidence vector of a subgraph in the ambient edge coordinates of `G`. -/
@[expose] noncomputable def edgeIncidenceVector {V : Type*} {G : SimpleGraph V}
    (R : Type*) [Zero R] [One R] (M : G.Subgraph) : G.edgeSet → R :=
  fun e ↦ @ite R (e.1 ∈ M.edgeSet) (Classical.propDecidable _) 1 0

open scoped Classical in
/-- The incidence coordinate is one for an edge of the subgraph and zero otherwise. -/
@[simp] theorem edgeIncidenceVector_apply {V : Type*} {G : SimpleGraph V}
    (R : Type*) [Zero R] [One R] (M : G.Subgraph) (e : G.edgeSet) :
    M.edgeIncidenceVector R e = if e.1 ∈ M.edgeSet then 1 else 0 :=
  rfl

end SimpleGraph.Subgraph

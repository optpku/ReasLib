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
# Vertex deletion and induced subgraphs

A simple graph `H` on the same vertex type as `G` with `H ≤ G` gives a
full-vertex subgraph of `G`. Deleting a vertex set from this subgraph
gives a graph isomorphic to the graph induced by `H` on the complementary
vertex set. Consequently, either graph is a tree exactly when the other is.
-/

public section

namespace SimpleGraph

/-- Deleting a vertex set from a full-vertex subgraph preserves treehood exactly when
the original graph induced on the complementary vertex set is a tree. -/
theorem toSubgraph_deleteVerts_coe_isTree_iff
    {V : Type*}
    (G H : SimpleGraph V)
    (h : H ≤ G)
    (S : Set V) :
    ((G.toSubgraph H h).deleteVerts S).coe.IsTree ↔ (H.induce Sᶜ).IsTree := by
  let toComplement : ((G.toSubgraph H h).deleteVerts S).verts → {v : V // v ∈ Sᶜ} :=
    fun v ↦ ⟨v.1, v.2.2⟩
  let fromComplement : {v : V // v ∈ Sᶜ} → ((G.toSubgraph H h).deleteVerts S).verts :=
    fun v ↦ ⟨v.1, ⟨Set.mem_univ v.1, v.2⟩⟩
  have hleft : Function.LeftInverse fromComplement toComplement := by
    intro v
    apply Subtype.ext
    rfl
  have hright : Function.RightInverse fromComplement toComplement := by
    intro v
    apply Subtype.ext
    rfl
  have hadj : ∀ u v,
      (H.induce Sᶜ).Adj (toComplement u) (toComplement v) ↔
        ((G.toSubgraph H h).deleteVerts S).coe.Adj u v := by
    intro u v
    change H.Adj u.1 v.1 ↔
      u.1 ∈ ((G.toSubgraph H h).deleteVerts S).verts ∧
        v.1 ∈ ((G.toSubgraph H h).deleteVerts S).verts ∧ H.Adj u.1 v.1
    exact ⟨fun huv ↦ ⟨u.property, v.property, huv⟩, fun huv ↦ huv.2.2⟩
  let deletionIso : ((G.toSubgraph H h).deleteVerts S).coe ≃g H.induce Sᶜ :=
    { toFun := toComplement
      invFun := fromComplement
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := fun {u v} ↦ hadj u v }
  exact deletionIso.isTree_iff

end SimpleGraph

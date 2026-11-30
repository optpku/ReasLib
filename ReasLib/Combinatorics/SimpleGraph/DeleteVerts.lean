module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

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

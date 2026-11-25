module

public import ReasLib.Algebra.BigOperators.OffDiag
public import ReasLib.Combinatorics.SimpleGraph.IncidentFinset
import Mathlib.Algebra.BigOperators.Sym
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Ring

@[expose] public section

/-- The edge coordinates of the complete graph on `Fin n`, indexed by unordered pairs of distinct
vertices. -/
abbrev complete_graph_edges (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- A non-diagonal unordered pair
is an edge of the complete graph. -/
private theorem completeGraphEdgeProperty {n : ℕ} (e : complete_graph_edges n) :
    e.1 ∈ (SimpleGraph.completeGraph (Fin n)).edgeSet := by
  rw [SimpleGraph.completeGraph_eq_top, SimpleGraph.edgeSet_top]
  exact e.2

/-- The canonical reinterpretation of a complete-graph edge coordinate as an edge of
`SimpleGraph.completeGraph (Fin n)`. -/
def completeGraphEdge {n : ℕ} (e : complete_graph_edges n) :
    (SimpleGraph.completeGraph (Fin n)).edgeSet :=
  ⟨e.1, by exact completeGraphEdgeProperty e⟩

/-- `complete_graph_edges n` coerces canonically to the edge type of
`SimpleGraph.completeGraph (Fin n)`. -/
instance instCoeCompleteGraphEdges {n : ℕ} : Coe (complete_graph_edges n) ((SimpleGraph.completeGraph (Fin n)).edgeSet) where
  coe := completeGraphEdge

/-- The canonical equivalence between the complete-graph edge coordinates `complete_graph_edges n`
and the edge type of `SimpleGraph.completeGraph (Fin n)`. -/
def completeGraphEdgeEquiv {n : ℕ} :
    complete_graph_edges n ≃ (SimpleGraph.completeGraph (Fin n)).edgeSet where
  toFun := completeGraphEdge
  invFun := fun e ↦ ⟨e.1, by simpa using e.2⟩
  left_inv := by
    intro e
    cases e
    rfl
  right_inv := by
    intro e
    cases e
    rfl

/-- Reindexing the graph-level incidence finset of `completeGraph (Fin n)` along
`completeGraphEdgeEquiv.symm` recovers the complete-graph edge coordinates incident to `i`. -/
theorem mem_completeGraph_incidentEdgeFinset_iff
    {n : ℕ} {i : Fin n} {e : complete_graph_edges n} :
    e ∈ (SimpleGraph.incidentEdgeFinset (SimpleGraph.completeGraph (Fin n)) i).map
      completeGraphEdgeEquiv.symm.toEmbedding ↔
      i ∈ (e : Sym2 (Fin n)) := by
  constructor
  · intro he
    rw [Finset.mem_map] at he
    rcases he with ⟨e', he', hcoe⟩
    have hmem : i ∈ (e' : Sym2 (Fin n)) :=
      SimpleGraph.mem_incidentEdgeFinset_iff.1 he'
    change completeGraphEdgeEquiv.symm e' = e at hcoe
    subst e
    exact hmem
  · intro he
    rw [Finset.mem_map]
    refine ⟨completeGraphEdgeEquiv e, ?_, by simp⟩
    exact SimpleGraph.mem_incidentEdgeFinset_iff.2 he

/-- Coercing an edge coordinate to the complete graph's edge set preserves its unordered pair. -/
@[simp] theorem completeGraphEdge_coe {n : ℕ} (e : complete_graph_edges n) :
    ((e : (SimpleGraph.completeGraph (Fin n)).edgeSet) : Sym2 (Fin n)) = e.1 :=
  rfl

/-- The complete graph on `Fin n` has `n.choose 2` edge coordinates. -/
theorem card_complete_graph_edges (n : ℕ) :
    Fintype.card (complete_graph_edges n) = Nat.choose n 2 := by
  simpa [complete_graph_edges] using
    (Sym2.card_subtype_not_diag :
      Fintype.card {e : Sym2 (Fin n) // ¬ e.IsDiag} = (Fintype.card (Fin n)).choose 2)

/-- Relabel a complete-graph edge by a permutation of the vertices, with inverse
induced by the inverse permutation. -/
def relabel_edge {n : ℕ} (π : Equiv.Perm (Fin n)) :
    complete_graph_edges n ≃ complete_graph_edges n where
  toFun e := ⟨e.1.map π, by
    -- A permutation preserves the fact that an unordered pair is non-diagonal.
    intro hdiag
    exact e.2 ((Sym2.isDiag_map π.injective).1 hdiag)⟩
  invFun e := ⟨e.1.map π.symm, by
    -- The inverse permutation preserves non-diagonality for the same reason.
    intro hdiag
    exact e.2 ((Sym2.isDiag_map π.symm.injective).1 hdiag)⟩
  left_inv e := by
    -- Relabeling by `π` and then by `π.symm` returns the original edge.
    apply Subtype.ext
    calc
      Sym2.map π.symm (Sym2.map π e.1) = Sym2.map (fun x : Fin n => x) e.1 := by
        have hm :
            Sym2.map π.symm (Sym2.map π e.1) =
              Sym2.map (fun x : Fin n => π.symm (π x)) e.1 := by
          simp [Sym2.map_map]
        exact hm.trans (by simp)
      _ = e.1 := by
        simp
  right_inv e := by
    -- The same calculation works in the opposite order.
    apply Subtype.ext
    calc
      Sym2.map π (Sym2.map π.symm e.1) = Sym2.map (fun x : Fin n => x) e.1 := by
        have hm :
            Sym2.map π (Sym2.map π.symm e.1) =
              Sym2.map (fun x : Fin n => π (π.symm x)) e.1 := by
          simp [Sym2.map_map]
        exact hm.trans (by simp)
      _ = e.1 := by
        simp

namespace SimpleGraph

/-- Summing a real function over all edges of a finite complete graph gives half the sum over
ordered pairs of distinct vertices. -/
theorem sum_edgeFinset_top_eq_half_sum_offDiag {V : Type*} [Fintype V] [LinearOrder V]
    (g : Sym2 V → ℝ) :
    ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, g e =
      (1 / 2 : ℝ) * ∑ p ∈ (Finset.univ : Finset V).offDiag, g (Sym2.mk.uncurry p) := by
  have hEdges : (⊤ : SimpleGraph V).edgeFinset =
      (Finset.univ.sym2.filter fun e : Sym2 V ↦ ¬ e.IsDiag) := by
    ext e
    simp [Finset.sym2_univ]
  rw [hEdges, Finset.sum_sym2_filter_not_isDiag]
  change _ = (1 / 2 : ℝ) * ∑ p ∈ (Finset.univ : Finset V).offDiag, g s(p.1, p.2)
  rw [Finset.sum_offDiag_eq_two_mul_sum_filter_lt (Finset.univ : Finset V)
    (fun i j ↦ g s(i, j)) (fun _ _ ↦ congrArg g Sym2.eq_swap)]
  ring

end SimpleGraph

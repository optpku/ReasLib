/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.BigOperators.OffDiag
public import ReasLib.Combinatorics.SimpleGraph.IncidentFinset
import Mathlib.Algebra.BigOperators.Sym
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Group.Pi.Basic

/-!
# Edge coordinates of complete graphs

The edge coordinates of the complete graph on `Fin n` are unordered pairs
of distinct vertices. They are equivalent to the graph’s edge type, so there
are `n.choose 2` coordinates. Vertex permutations relabel them, and the edges
on `Fin (n + 1)` split into edges incident to the last vertex and edges among
the first `n` vertices.

Each vertex of the complete graph on `Fin n` has `n - 1` incident edges.
A real-valued sum over all edges is half the corresponding sum over ordered
pairs of distinct vertices.
-/

@[expose] public section

/-- The edge coordinates of the complete graph on `Fin n`, indexed by unordered pairs of distinct
vertices. -/
abbrev complete_graph_edges (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/- From the traveling salesman polytope by Ziyu Wang and Zaiwen Wen. -/
/-- Two distinct vertices determine a non-diagonal edge. -/
private theorem Sym2.mk_not_isDiag_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ¬ (s(i, j) : Sym2 (Fin n)).IsDiag := by
  -- Distinct endpoints define a genuine complete-graph edge.
  rw [Sym2.mk_isDiag_iff]
  exact hij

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

namespace CompleteGraphEdge

/-- The unordered pair joining `i.castSucc` to the last vertex of `Fin (n + 1)` is not diagonal.
-/
theorem toLast_not_isDiag (n : ℕ) (i : Fin n) :
    ¬ (s(i.castSucc, Fin.last n) : Sym2 (Fin (n + 1))).IsDiag := by
  -- The last vertex is never in the image of `Fin.castSucc`.
  simp [Sym2.mk_isDiag_iff]

/-- The edge of the complete graph on `Fin (n + 1)` joining `i.castSucc` to `Fin.last n`. -/
def toLast (n : ℕ) (i : Fin n) : complete_graph_edges (n + 1) :=
  ⟨s(i.castSucc, Fin.last n), toLast_not_isDiag n i⟩

/-- Distinct vertices of `Fin n` determine a non-diagonal edge in the complete graph on
`Fin (n + 1)`. -/
theorem castSuccPair_not_isDiag {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ¬ (s(i.castSucc, j.castSucc) : Sym2 (Fin (n + 1))).IsDiag := by
  -- Injectivity of `Fin.castSucc` transports non-equality to the larger complete graph.
  simpa [Sym2.mk_isDiag_iff] using hij

/-- The edge of the complete graph on `Fin (n + 1)` joining the distinct vertices `i.castSucc`
and `j.castSucc`. -/
def castSuccPair {n : ℕ} (i j : Fin n) (hij : i ≠ j) : complete_graph_edges (n + 1) :=
  ⟨s(i.castSucc, j.castSucc), castSuccPair_not_isDiag hij⟩

/-- Swapping the two endpoints of an internal edge does not change the
edge coordinate. -/
theorem castSuccPair_swap {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    castSuccPair i j hij = castSuccPair j i hij.symm := by
  -- The two subtype values agree because `Sym2` forgets endpoint order.
  apply Subtype.ext
  exact Sym2.eq_swap

/-- Every non-diagonal edge of `K_{n+1}` is either incident to the last
vertex or lies entirely inside the first `n` vertices. -/
theorem lastCases {n : ℕ} (e : complete_graph_edges (n + 1)) :
    (∃ i : Fin n, e = toLast n i) ∨
      ∃ i j : Fin n, ∃ hij : i ≠ j, e = castSuccPair i j hij := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | h u v =>
      rcases Fin.eq_castSucc_or_eq_last u with ⟨i, rfl⟩ | rfl
      · rcases Fin.eq_castSucc_or_eq_last v with ⟨j, rfl⟩ | rfl
        · by_cases hij : i = j
          · exfalso
            exact he (by simp [Sym2.mk_isDiag_iff, hij])
          · right
            exact ⟨i, j, hij, by rfl⟩
        · left
          exact ⟨i, by rfl⟩
      · rcases Fin.eq_castSucc_or_eq_last v with ⟨j, rfl⟩ | rfl
        · left
          exact ⟨j, by
            apply Subtype.ext
            exact Sym2.eq_swap⟩
        · exfalso
          exact he (by simp [Sym2.mk_isDiag_iff])

end CompleteGraphEdge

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

namespace CompleteGraphEdges

open SimpleGraph

/-- Summing a single-edge basis vector over the incident complete-graph
edge coordinates at `i` just tests whether the chosen edge is incident to `i`. -/
lemma incident_sum_single
    {n : ℕ} (i : Fin n) (e : complete_graph_edges n) (a : ℝ) :
    ((incidentEdgeFinset (SimpleGraph.completeGraph (Fin n)) i).map
        completeGraphEdgeEquiv.symm.toEmbedding).sum (Pi.single e a) =
      if i ∈ (e : Sym2 (Fin n)) then a else 0 := by
  have hfilter :
      ((incidentEdgeFinset (SimpleGraph.completeGraph (Fin n)) i).map
          completeGraphEdgeEquiv.symm.toEmbedding) =
        Finset.univ.filter fun e' : complete_graph_edges n ↦ i ∈ (e' : Sym2 (Fin n)) := by
    -- Normalize the graph-level incident-edge owner to the coordinate filter.
    ext e'
    constructor
    · intro he
      have hmem : i ∈ (e' : Sym2 (Fin n)) :=
        mem_completeGraph_incidentEdgeFinset_iff.1 he
      simpa [Finset.mem_filter] using hmem
    · intro he
      exact mem_completeGraph_incidentEdgeFinset_iff.2
        (by simpa [Finset.mem_filter] using he)
  rw [hfilter, Finset.sum_filter]
  by_cases hi : i ∈ (e : Sym2 (Fin n))
  · -- The chosen coordinate is the unique nonzero term of the filtered basis vector.
    rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ e)]
    · simp [hi]
    · intro e' _ he'
      by_cases hie' : i ∈ (e' : Sym2 (Fin n))
      · simp [he', hie']
      · simp [hie']
  · -- Off the chosen endpoint pair every filtered basis contribution vanishes.
    rw [ite_eq_right hi]
    refine Finset.sum_eq_zero ?_
    intro e' he'
    by_cases hie' : i ∈ (e' : Sym2 (Fin n))
    · have he'ne : e' ≠ e := by
        intro heq
        apply hi
        simpa [heq] using hie'
      simp [hie', he'ne]
    · simp [hie']

/-- The complete-graph incident-edge finset at a vertex has cardinality
`n - 1`. -/
lemma card_incident_finset
    (n : ℕ) (v : Fin n) :
    ((incidentEdgeFinset (SimpleGraph.completeGraph (Fin n)) v).map
      completeGraphEdgeEquiv.symm.toEmbedding).card = n - 1 := by
  let incidentFinsetEquiv :
      {e : (SimpleGraph.completeGraph (Fin n)).edgeSet //
        e ∈ incidentEdgeFinset (SimpleGraph.completeGraph (Fin n)) v} ≃
      {e : (SimpleGraph.completeGraph (Fin n)).edgeSet // v ∈ (e : Sym2 (Fin n))} :=
    { toFun := fun e ↦ ⟨e.1, mem_incidentEdgeFinset_iff.mp e.2⟩
      invFun := fun e ↦ ⟨e.1, mem_incidentEdgeFinset_iff.mpr e.2⟩
      left_inv := by
        intro e
        cases e
        rfl
      right_inv := by
        intro e
        cases e
        rfl }
  let incidentEquiv :
      {e : (SimpleGraph.completeGraph (Fin n)).edgeSet // v ∈ (e : Sym2 (Fin n))} ≃
        (SimpleGraph.completeGraph (Fin n)).incidenceSet v :=
    { toFun := fun e ↦ ⟨e.1, e.1.2, e.2⟩
      invFun := fun e ↦ ⟨⟨e.1, e.2.1⟩, e.2.2⟩
      left_inv := by
        intro e
        cases e
        rfl
      right_inv := by
        intro e
        cases e
        rfl }
  -- Count incident edges by transporting the finset filter to the graph's incidence-set owner.
  calc
    ((incidentEdgeFinset (SimpleGraph.completeGraph (Fin n)) v).map
        completeGraphEdgeEquiv.symm.toEmbedding).card
        = (incidentEdgeFinset (SimpleGraph.completeGraph (Fin n)) v).card := by
            simp
    _ = Fintype.card
          {e : (SimpleGraph.completeGraph (Fin n)).edgeSet //
            e ∈ incidentEdgeFinset (SimpleGraph.completeGraph (Fin n)) v} := by
          symm
          exact Fintype.card_ofFinset
            (incidentEdgeFinset (SimpleGraph.completeGraph (Fin n)) v) (by intro e; rfl)
    _ =
        Fintype.card
          {e : (SimpleGraph.completeGraph (Fin n)).edgeSet // v ∈ (e : Sym2 (Fin n))} := by
          exact Fintype.card_congr incidentFinsetEquiv
    _ = (SimpleGraph.completeGraph (Fin n)).degree v := by
          calc
            Fintype.card {e : (SimpleGraph.completeGraph (Fin n)).edgeSet // v ∈ (e : Sym2 (Fin n))}
                = Fintype.card ((SimpleGraph.completeGraph (Fin n)).incidenceSet v) := by
                    exact Fintype.card_congr incidentEquiv
            _ = (SimpleGraph.completeGraph (Fin n)).degree v := by
                  exact (SimpleGraph.completeGraph (Fin n)).card_incidenceSet_eq_degree v
    _ = n - 1 := by
          simp

end CompleteGraphEdges

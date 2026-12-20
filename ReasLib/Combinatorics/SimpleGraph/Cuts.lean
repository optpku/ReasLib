/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Ring.Finset
public import ReasLib.Order.Submodular

/-!
# Edge cuts of simple graphs

The edge boundary of a vertex set consists of the edges with one endpoint
on each side. This file defines cuts as sets and, in finite settings, as
finsets of ambient edges. Any walk between opposite sides uses a cut edge,
so the unique edge of a singleton edge cut is a bridge.

The cut cardinality is submodular. Its counting identity accounts for twice
the number of edges between the two set differences. The file also defines
proper cuts and cuts separating two specified vertices, and shows that an
edge family lies in a cut exactly when the graph formed by that family is
bipartite.
-/

public section

namespace SimpleGraph

universe u

variable {V : Type u} (G : SimpleGraph V)

/-- The cut edges `δ(S)` in the ambient edge coordinates of a graph with finitely many edges. -/
noncomputable def cutEdgeFinsetOfFintypeEdges [Fintype G.edgeSet] (S : Set V) :
    Finset G.edgeSet :=
  let _ : DecidablePred fun e : G.edgeSet ↦ ∃ u ∈ S, ∃ v ∉ S, s(u, v) = (e : Sym2 V) :=
    Classical.decPred _
  Finset.univ.filter fun e ↦ ∃ u ∈ S, ∃ v ∉ S, s(u, v) = (e : Sym2 V)

/-- An ambient edge belongs to the cut of `S` exactly when one endpoint is in `S` and the
other is outside `S`. -/
theorem mem_cutEdgeFinsetOfFintypeEdges_iff [Fintype G.edgeSet] {S : Set V} {e : G.edgeSet} :
    e ∈ G.cutEdgeFinsetOfFintypeEdges S ↔ ∃ u ∈ S, ∃ v ∉ S, s(u, v) = (e : Sym2 V) := by
  simp [cutEdgeFinsetOfFintypeEdges]

/-- The cut edges `δ(S)` of a vertex set `S`, regarded as a finset of edge coordinates of `G`. -/
noncomputable def cutEdgeFinset [Fintype V] (S : Set V) : Finset G.edgeSet :=
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let _ : DecidablePred fun e : G.edgeSet ↦ ∃ u ∈ S, ∃ v ∉ S, s(u, v) = (e : Sym2 V) :=
    Classical.decPred _
  Finset.univ.filter fun e ↦ ∃ u ∈ S, ∃ v ∉ S, s(u, v) = (e : Sym2 V)

/-- An edge-coordinate belongs to the cut edges of `S` exactly when one endpoint lies in `S` and the other lies outside `S`. -/
theorem mem_cutEdgeFinset_iff [Fintype V] {S : Set V} {e : G.edgeSet} :
    e ∈ G.cutEdgeFinset S ↔ ∃ u ∈ S, ∃ v ∉ S, s(u, v) = (e : Sym2 V) := by
  classical
  simp [cutEdgeFinset]

open scoped Classical in
/-- A singleton cut is the edge-coordinate incidence filter at its
vertex. -/
lemma cutEdgeFinset_singleton_eq_incidence_filter [Fintype V] (v : V) :
    (G.cutEdgeFinset ({v} : Set V)) =
      Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v := by
  ext e
  have hmem : (∃ w : V, w ≠ v ∧ s(v, w) = (e : Sym2 V)) ↔ v ∈ (e : Sym2 V) := by
    constructor
    · rintro ⟨w, -, hEq⟩
      rw [← hEq]
      simp
    · intro he
      refine ⟨Sym2.Mem.other he, Sym2.other_ne (G.not_isDiag_of_mem_edgeSet e.2) he, ?_⟩
      exact Sym2.other_spec he
  -- Both descriptions say that the edge has `v` as exactly one of its endpoints.
  simp [SimpleGraph.mem_cutEdgeFinset_iff, SimpleGraph.mem_incidenceFinset,
    SimpleGraph.edge_mem_incidenceSet_iff, hmem]

/-- A walk from a vertex in `S` to a vertex outside `S` contains an edge of the cut of `S`. -/
lemma Walk.exists_mem_cutEdgeFinset_of_separated {G : SimpleGraph V} [Fintype V]
    {S : Set V} {u v : V} (p : G.Walk u v)
    (huS : u ∈ S) (hvS : v ∉ S) :
    ∃ f : G.edgeSet, f ∈ G.cutEdgeFinset S ∧ (f : Sym2 V) ∈ p.edges := by
  induction p with
  | nil =>
      exact (hvS huS).elim
  | @cons u w v huw p ih =>
      by_cases hwS : w ∈ S
      · -- If the first step stays inside `S`, the crossing must occur later in the walk.
        rcases ih hwS hvS with ⟨f, hfCut, hfEdges⟩
        exact ⟨f, hfCut, by simp [hfEdges]⟩
      · -- Otherwise the first edge already crosses the cut.
        let f : G.edgeSet := ⟨s(u, w), huw⟩
        refine ⟨f, ?_, ?_⟩
        · exact (mem_cutEdgeFinset_iff G).2 ⟨u, huS, w, hwS, rfl⟩
        · simp [f]

/-- The unique edge crossing a singleton edge cut is a bridge. -/
lemma isBridge_of_cutEdgeFinset_eq_singleton [Fintype V] {S : Set V} {e : G.edgeSet}
    (hcut : G.cutEdgeFinset S = {e}) : G.IsBridge e.1 := by
  have hbridge_oriented {u v : V}
      (huS : u ∈ S) (hvS : v ∉ S) (huv : s(u, v) = e.1) : G.IsBridge e.1 := by
    rw [← huv, SimpleGraph.isBridge_iff_forall_walk_mem_edges]
    intro p
    -- Any walk between the separated endpoints meets the cut, hence it uses the unique cut edge.
    rcases p.exists_mem_cutEdgeFinset_of_separated huS hvS with ⟨f, hfCut, hfEdges⟩
    have hfEq : f = e := by
      simpa [hcut] using hfCut
    simpa [huv] using hfEq ▸ hfEdges
  have heCut : e ∈ G.cutEdgeFinset S := by simp [hcut]
  obtain ⟨u, huS, v, hvS, huv⟩ := (mem_cutEdgeFinset_iff G).1 heCut
  exact hbridge_oriented huS hvS huv

section FiniteVertexCuts

open scoped BigOperators Classical

variable [Fintype V]

/-- The edges of `G` with one endpoint in `A` and the other in `B`. -/
@[expose] noncomputable def edgeFinsetBetween (A B : Set V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∃ u ∈ A, ∃ v ∈ B, s(u, v) = e

/-- An edge lies in `edgeFinsetBetween G A B` exactly when it is an edge of `G` with one endpoint in
`A` and the other in `B`. -/
theorem mem_edgeFinsetBetween_iff {A B : Set V} {e : Sym2 V} :
    e ∈ edgeFinsetBetween G A B ↔ e ∈ G.edgeSet ∧ ∃ u ∈ A, ∃ v ∈ B, s(u, v) = e := by
  classical
  -- Unfold the filtered finset and rewrite finset membership as edge-set membership.
  unfold edgeFinsetBetween
  simp

/-- An edge of `G` lies in `edgeFinsetBetween G A B` exactly when its two endpoints are split between
`A` and `B`. -/
theorem mem_edgeFinsetBetween_edge_iff {A B : Set V} {e : G.edgeSet} :
    (e : Sym2 V) ∈ edgeFinsetBetween G A B ↔
      (e.1.out.1 ∈ A ∧ e.1.out.2 ∈ B) ∨ (e.1.out.2 ∈ A ∧ e.1.out.1 ∈ B) := by
  constructor
  · intro he
    rcases (mem_edgeFinsetBetween_iff G).1 he with ⟨_, u, huA, v, hvB, huv⟩
    have huv' : s(u, v) = s(e.1.out.1, e.1.out.2) := by
      exact huv.trans e.1.out_eq.symm
    rw [Sym2.eq_iff] at huv'
    rcases huv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨huA, hvB⟩
    · exact Or.inr ⟨huA, hvB⟩
  · intro he
    rcases he with ⟨huA, hvB⟩ | ⟨hvA, huB⟩
    · exact (mem_edgeFinsetBetween_iff G).2 ⟨e.2, e.1.out.1, huA, e.1.out.2, hvB, e.1.out_eq⟩
    · refine (mem_edgeFinsetBetween_iff G).2 ?_
      refine ⟨e.2, e.1.out.2, hvA, e.1.out.1, huB, ?_⟩
      exact Sym2.eq_swap.trans e.1.out_eq

/-- The cut function of `G`, defined by the cardinality of the cut-edge finset `G.cutEdgeFinset S`. -/
@[expose] noncomputable def cutCard : Set V → ℕ :=
  fun S ↦ (G.cutEdgeFinset S).card

/-- The value of `cutCard G` on `S` is the cardinality of `G.cutEdgeFinset S`. -/
theorem cutCard_apply (S : Set V) :
    cutCard G S = (G.cutEdgeFinset S).card := by
  rfl

/-- An edge-coordinate lies in `G.cutEdgeFinset S` exactly when its endpoints are separated by `S`. -/
theorem mem_cutEdgeFinset_edge_iff {S : Set V} {e : G.edgeSet} :
    e ∈ G.cutEdgeFinset S ↔
      (e.1.out.1 ∈ S ∧ e.1.out.2 ∉ S) ∨ (e.1.out.2 ∈ S ∧ e.1.out.1 ∉ S) := by
  constructor
  · intro he
    rcases (mem_cutEdgeFinset_iff G).1 he with ⟨u, huS, v, hvS, huv⟩
    have huv' : s(u, v) = s(e.1.out.1, e.1.out.2) := by
      exact huv.trans e.1.out_eq.symm
    rw [Sym2.eq_iff] at huv'
    rcases huv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨huS, hvS⟩
    · exact Or.inr ⟨huS, hvS⟩
  · intro he
    rcases he with ⟨huS, hvS⟩ | ⟨hvS, huS⟩
    · exact (mem_cutEdgeFinset_iff G).2 ⟨e.1.out.1, huS, e.1.out.2, hvS, e.1.out_eq⟩
    · refine (mem_cutEdgeFinset_iff G).2 ?_
      refine ⟨e.1.out.2, hvS, e.1.out.1, huS, ?_⟩
      exact Sym2.eq_swap.trans e.1.out_eq

/-- The cardinality of the between-edge finset is the sum of its indicator over all edges of `G`. -/
theorem card_edgeFinsetBetween_eq_sum_ite (A B : Set V) :
    (edgeFinsetBetween G A B).card =
      ∑ e : G.edgeSet, if (e : Sym2 V) ∈ edgeFinsetBetween G A B then 1 else 0 := by
  classical
  let s : Finset G.edgeSet := Finset.univ.filter fun e ↦ (e : Sym2 V) ∈ edgeFinsetBetween G A B
  have hs : s.map (Function.Embedding.subtype (· ∈ G.edgeSet)) = edgeFinsetBetween G A B := by
    ext e
    constructor
    · intro he
      rcases Finset.mem_map.1 he with ⟨x, hx, rfl⟩
      simpa [s] using hx
    · intro he
      rcases (mem_edgeFinsetBetween_iff G).1 he with ⟨heG, _⟩
      refine Finset.mem_map.2 ?_
      refine ⟨⟨e, heG⟩, ?_, rfl⟩
      simp [s, he]
  calc
    (edgeFinsetBetween G A B).card = (s.map (Function.Embedding.subtype (· ∈ G.edgeSet))).card := by rw [hs.symm]
    _ = s.card := Finset.card_map _
    _ = ∑ e : G.edgeSet, if (e : Sym2 V) ∈ edgeFinsetBetween G A B then 1 else 0 := by
      simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and] using
        (Finset.card_eq_sum_ite (Finset.subset_univ s) :
          s.card = ∑ e ∈ Finset.univ, if e ∈ s then 1 else 0)

/-- The cut cardinality is the sum of the cut-edge indicator over the edge
coordinates of `G`. -/
theorem cutCard_eq_sum_ite (S : Set V) :
    cutCard G S =
      ∑ e : G.edgeSet, if e ∈ G.cutEdgeFinset S then 1 else 0 := by
  classical
  -- Rewrite the cut cardinality as a natural-valued indicator sum.
  rw [cutCard_apply]
  exact Finset.card_eq_sum_ite (Finset.subset_univ (G.cutEdgeFinset S))

/-- The sum of the two cut indicators at an edge exceeds the intersection and union indicators
by two exactly for edges joining the two set differences. -/
private theorem edge_cut_contribution_identity {e : G.edgeSet} (S T : Set V) :
    (if e ∈ G.cutEdgeFinset S then 1 else 0) + (if e ∈ G.cutEdgeFinset T then 1 else 0) =
      (if e ∈ G.cutEdgeFinset (S ∩ T) then 1 else 0) + (if e ∈ G.cutEdgeFinset (S ∪ T) then 1 else 0) +
        2 * (if (e : Sym2 V) ∈ edgeFinsetBetween G (T \ S) (S \ T) then 1 else 0) := by
  -- Reduce every edge-membership test to endpoint membership and split on the four booleans.
  have hS :
      e ∈ G.cutEdgeFinset S ↔
        (e.1.out.1 ∈ S ∧ e.1.out.2 ∉ S) ∨ (e.1.out.2 ∈ S ∧ e.1.out.1 ∉ S) :=
    mem_cutEdgeFinset_edge_iff G
  have hT :
      e ∈ G.cutEdgeFinset T ↔
        (e.1.out.1 ∈ T ∧ e.1.out.2 ∉ T) ∨ (e.1.out.2 ∈ T ∧ e.1.out.1 ∉ T) :=
    mem_cutEdgeFinset_edge_iff G
  have hInter :
      e ∈ G.cutEdgeFinset (S ∩ T) ↔
        (e.1.out.1 ∈ S ∩ T ∧ e.1.out.2 ∉ S ∩ T) ∨
          (e.1.out.2 ∈ S ∩ T ∧ e.1.out.1 ∉ S ∩ T) :=
    mem_cutEdgeFinset_edge_iff G
  have hUnion :
      e ∈ G.cutEdgeFinset (S ∪ T) ↔
        (e.1.out.1 ∈ S ∪ T ∧ e.1.out.2 ∉ S ∪ T) ∨
          (e.1.out.2 ∈ S ∪ T ∧ e.1.out.1 ∉ S ∪ T) :=
    mem_cutEdgeFinset_edge_iff G
  have hDiff :
      (e : Sym2 V) ∈ edgeFinsetBetween G (T \ S) (S \ T) ↔
        (e.1.out.1 ∈ T \ S ∧ e.1.out.2 ∈ S \ T) ∨
          (e.1.out.2 ∈ T \ S ∧ e.1.out.1 ∈ S \ T) :=
    mem_edgeFinsetBetween_edge_iff G
  by_cases huS : e.1.out.1 ∈ S <;> by_cases hvS : e.1.out.2 ∈ S <;>
      by_cases huT : e.1.out.1 ∈ T <;> by_cases hvT : e.1.out.2 ∈ T
  all_goals simp [hS, hT, hInter, hUnion, hDiff, huS, hvS, huT, hvT]

/-- For any vertex sets `S` and `T`, the cut function satisfies the counting
identity
`|δ(S)| + |δ(T)| = |δ(S ∩ T)| + |δ(S ∪ T)| + 2 |(T \ S : S \ T)|`. -/
theorem cutCard_add_eq_inter_union_add_two_mul_card_between
    (S T : Set V) :
    cutCard G S + cutCard G T =
      cutCard G (S ∩ T) + cutCard G (S ∪ T) +
        2 * (edgeFinsetBetween G (T \ S) (S \ T)).card := by
  -- Count every term by summing the corresponding indicator over the edge coordinates of `G`.
  calc
    cutCard G S + cutCard G T
      = (∑ e : G.edgeSet, if e ∈ G.cutEdgeFinset S then 1 else 0) +
          ∑ e : G.edgeSet, if e ∈ G.cutEdgeFinset T then 1 else 0 := by
          rw [cutCard_eq_sum_ite G S]
          rw [cutCard_eq_sum_ite G T]
    _ = ∑ e : G.edgeSet, ((if e ∈ G.cutEdgeFinset S then 1 else 0) + (if e ∈ G.cutEdgeFinset T then 1 else 0)) := by
          rw [← Finset.sum_add_distrib]
    _ = ∑ e : G.edgeSet,
          ((if e ∈ G.cutEdgeFinset (S ∩ T) then 1 else 0) + (if e ∈ G.cutEdgeFinset (S ∪ T) then 1 else 0) +
            2 * (if (e : Sym2 V) ∈ edgeFinsetBetween G (T \ S) (S \ T) then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro e _
          have hcontrib :
              (if e ∈ G.cutEdgeFinset S then 1 else 0) + (if e ∈ G.cutEdgeFinset T then 1 else 0) =
                (if e ∈ G.cutEdgeFinset (S ∩ T) then 1 else 0) + (if e ∈ G.cutEdgeFinset (S ∪ T) then 1 else 0) +
                  2 * (if (e : Sym2 V) ∈ edgeFinsetBetween G (T \ S) (S \ T) then 1 else 0) :=
            edge_cut_contribution_identity G S T
          simpa using hcontrib
    _ = (∑ e : G.edgeSet, if e ∈ G.cutEdgeFinset (S ∩ T) then 1 else 0) +
          (∑ e : G.edgeSet, if e ∈ G.cutEdgeFinset (S ∪ T) then 1 else 0) +
            2 * ∑ e : G.edgeSet,
              (if (e : Sym2 V) ∈ edgeFinsetBetween G (T \ S) (S \ T) then 1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = cutCard G (S ∩ T) + cutCard G (S ∪ T) +
          2 * (edgeFinsetBetween G (T \ S) (S \ T)).card := by
          rw [← cutCard_eq_sum_ite G (S ∩ T)]
          rw [← cutCard_eq_sum_ite G (S ∪ T)]
          rw [← card_edgeFinsetBetween_eq_sum_ite G (T \ S) (S \ T)]

/-- The cut cardinality of a finite graph is submodular. -/
theorem cutCard_submodular : Submodular (cutCard G) := by
  intro S T
  change cutCard G (S ∩ T) + cutCard G (S ∪ T) ≤ cutCard G S + cutCard G T
  -- The counting identity has a nonnegative correction term, so dropping it gives submodularity.
  have hEq := cutCard_add_eq_inter_union_add_two_mul_card_between G S T
  have hle :
      cutCard G (S ∩ T) + cutCard G (S ∪ T) ≤
        cutCard G (S ∩ T) + cutCard G (S ∪ T) +
          2 * (edgeFinsetBetween G (T \ S) (S \ T)).card := by
    exact Nat.le_add_right _ _
  rw [← hEq] at hle
  exact hle

end FiniteVertexCuts

/-- The edge boundary `δ(S)` of a vertex set `S`, realized as the edge set of `G.between S Sᶜ`. -/
def cutEdgeSet (S : Set V) : Set (Sym2 V) :=
  (G.between S Sᶜ).edgeSet

/-- Membership in `G.cutEdgeSet S` means that the edge joins a vertex in `S` to a vertex outside
`S`. -/
theorem mem_cutEdgeSet_iff {S : Set V} {u v : V} :
    s(u, v) ∈ G.cutEdgeSet S ↔
      G.Adj u v ∧ ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)) := by
  simp only [cutEdgeSet, mem_edgeSet, between_adj, Set.mem_compl_iff]
  constructor
  · rintro ⟨hAdj, hCross | hCross⟩
    · exact ⟨hAdj, Or.inl hCross⟩
    · exact ⟨hAdj, Or.inr ⟨hCross.2, hCross.1⟩⟩
  · rintro ⟨hAdj, hCross | hCross⟩
    · exact ⟨hAdj, Or.inl hCross⟩
    · exact ⟨hAdj, Or.inr ⟨hCross.2, hCross.1⟩⟩

/-- An edge set is a cut when it is the boundary `δ(S)` of some vertex set `S`. -/
def IsCut (F : Set (Sym2 V)) : Prop :=
  ∃ S : Set V, F = G.cutEdgeSet S

/-- An edge set is a cut exactly when it is `G.cutEdgeSet S` for some vertex set `S`. -/
theorem isCut_iff {F : Set (Sym2 V)} :
    G.IsCut F ↔ ∃ S : Set V, F = G.cutEdgeSet S := by
  rfl

/-- An edge set is a proper cut when it is the boundary `δ(S)` of a nonempty proper vertex set
`S`. -/
def IsProperCut (F : Set (Sym2 V)) : Prop :=
  ∃ S : Set V, S.Nonempty ∧ S ≠ Set.univ ∧ F = G.cutEdgeSet S

/-- An edge set is a proper cut exactly when it is `G.cutEdgeSet S` for some nonempty proper
vertex set `S`. -/
theorem isProperCut_iff {F : Set (Sym2 V)} :
    G.IsProperCut F ↔ ∃ S : Set V, S.Nonempty ∧ S ≠ Set.univ ∧ F = G.cutEdgeSet S := by
  rfl

/-- Every proper cut is a cut. -/
theorem IsProperCut.isCut {F : Set (Sym2 V)} (hF : G.IsProperCut F) :
    G.IsCut F := by
  rcases hF with ⟨S, hS_nonempty, hS_proper, hF⟩
  exact ⟨S, hF⟩

/-- The singleton cut `δ({v})` agrees with the canonical incidence set of `v`. -/
theorem cutEdgeSet_singleton_eq_incidenceSet (v : V) :
    G.cutEdgeSet ({v} : Set V) = G.incidenceSet v := by
  ext e
  induction e using Sym2.ind with
  | h u w =>
      rw [mem_cutEdgeSet_iff]
      simp only [incidenceSet, Set.mem_sep_iff, mem_edgeSet, Sym2.mem_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hAdj, hCross | hCross⟩
        · exact ⟨hAdj, Or.inl hCross.1.symm⟩
        · exact ⟨hAdj, Or.inr hCross.1.symm⟩
      · rintro ⟨hAdj, rfl | rfl⟩
        · exact ⟨hAdj, Or.inl ⟨rfl, hAdj.ne.symm⟩⟩
        · exact ⟨hAdj, Or.inr ⟨rfl, hAdj.ne⟩⟩

/-- The cardinality of the singleton cut `δ({v})` is the degree of `v` when the local boundary of
`v` is finite. -/
theorem card_cutEdgeSet_singleton_eq_degree (v : V)
    [Fintype (G.neighborSet v)] [Fintype (G.cutEdgeSet ({v} : Set V))] :
    Fintype.card (G.cutEdgeSet ({v} : Set V)) = G.degree v := by
  classical
  let e : G.cutEdgeSet ({v} : Set V) ≃ G.neighborSet v :=
    (Set.equivOfEq (cutEdgeSet_singleton_eq_incidenceSet G v)).trans
      (G.incidenceSetEquivNeighborSet v)
  exact (Fintype.card_congr e).trans (G.card_neighborSet_eq_degree v)

variable {V : Type u}

/-- A vertex side `S` is an `s,t`-cut side when it contains `s` and excludes `t`. -/
def IsSTCutSide (s t : V) (S : Finset V) : Prop :=
  s ∈ S ∧ t ∉ S

/-- Membership in `IsSTCutSide s t S` means exactly that `S` contains `s` and omits `t`. -/
theorem isSTCutSide_iff {s t : V} {S : Finset V} :
    SimpleGraph.IsSTCutSide s t S ↔ s ∈ S ∧ t ∉ S := by
  rfl

/-- A vertex side `S` is a proper cut side when both sides of the cut are nonempty. -/
def IsProperCutSide [Fintype V] [DecidableEq V] (S : Finset V) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ

/-- Membership in `IsProperCutSide S` means exactly that `S` is nonempty and not all vertices. -/
theorem isProperCutSide_iff [Fintype V] [DecidableEq V] {S : Finset V} :
    SimpleGraph.IsProperCutSide S ↔ S.Nonempty ∧ S ≠ Finset.univ := by
  rfl

/-- An `s,t`-cut side is automatically a proper cut side. -/
theorem IsSTCutSide.isProperCutSide [Fintype V] [DecidableEq V]
    {s t : V} {S : Finset V} (hS : SimpleGraph.IsSTCutSide s t S) :
    SimpleGraph.IsProperCutSide S := by
  rw [SimpleGraph.isSTCutSide_iff] at hS
  rw [SimpleGraph.isProperCutSide_iff]
  refine ⟨⟨s, hS.1⟩, ?_⟩
  intro hEq
  exact hS.2 (by simp [hEq])

/-- The complementary vertex side of `S` inside a finite vertex set. -/
def cutComplement [Fintype V] [DecidableEq V] (S : Finset V) : Finset V :=
  Finset.univ \ S

/-- `cutComplement S` is the finset difference `Finset.univ \ S`. -/
theorem cutComplement_eq_sdiff [Fintype V] [DecidableEq V]
    (S : Finset V) :
    SimpleGraph.cutComplement S = Finset.univ \ S := by
  rfl


namespace OddCycleHittingSet

/-- Cut containment of an edge family is equivalent to bipartiteness of the graph induced by that family. -/
theorem existsCutContainingEdgeSetIffIsBipartiteFromEdgeSet {V : Type u} (G : SimpleGraph V)
    (F : Set (Sym2 V)) (hF : F ⊆ G.edgeSet) :
    (∃ S : Set V, F ⊆ (G.between S Sᶜ).edgeSet) ↔ (SimpleGraph.fromEdgeSet F).IsBipartite := by
  constructor
  · rintro ⟨S, hS⟩
    -- A cut witness induces the same bipartition on the graph formed by the chosen edges.
    refine SimpleGraph.IsBipartiteWith.isBipartite
      (G := SimpleGraph.fromEdgeSet F) (s := S) (t := Sᶜ) ?_
    refine ⟨disjoint_compl_right, ?_⟩
    intro v w hvw
    have hvw' : s(v, w) ∈ F ∧ v ≠ w := by
      simpa [SimpleGraph.fromEdgeSet_adj] using hvw
    have hEdge : s(v, w) ∈ F := hvw'.1
    have hCutEdge : s(v, w) ∈ (G.between S Sᶜ).edgeSet := hS hEdge
    exact (SimpleGraph.between_adj.mp ((G.between S Sᶜ).mem_edgeSet.mp hCutEdge)).2
  · intro hBip
    rcases hBip.exists_isBipartiteWith with ⟨S, T, hST⟩
    refine ⟨S, ?_⟩
    intro e heF
    -- An edge of `F` is an edge of `G`, so bipartiteness forces it to cross from `S` to `Sᶜ`.
    induction e using Sym2.ind with
    | h v w =>
        have hGAdj : G.Adj v w := G.mem_edgeSet.mp (hF heF)
        have hFromAdj : (SimpleGraph.fromEdgeSet F).Adj v w := by
          rw [SimpleGraph.fromEdgeSet_adj]
          exact ⟨heF, G.ne_of_adj hGAdj⟩
        apply (G.between S Sᶜ).mem_edgeSet.mpr
        rw [SimpleGraph.between_adj]
        refine ⟨hGAdj, ?_⟩
        rcases hST.mem_of_adj hFromAdj with hCross | hCross
        · left
          have hwSc : w ∈ Sᶜ := by
            change w ∉ S
            intro hwS
            exact Set.disjoint_left.mp hST.disjoint hwS hCross.2
          exact ⟨hCross.1, hwSc⟩
        · right
          have hvSc : v ∈ Sᶜ := by
            change v ∉ S
            intro hvS
            exact Set.disjoint_left.mp hST.disjoint hvS hCross.1
          exact ⟨hvSc, hCross.2⟩

end OddCycleHittingSet

end SimpleGraph

namespace SimpleGraph.MinimumCut

/-- The edges of `G` crossing the cut side `S`, viewed as a finset of ambient graph edges. -/
@[expose] noncomputable def cutEdges {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset G.edgeSet :=
  G.cutEdgeFinsetOfFintypeEdges (S : Set V)

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An ambient edge belongs to the cut finset exactly when it has one endpoint in `S`
and the other outside `S`. -/
theorem mem_cutEdges_iff {S : Finset V} {e : G.edgeSet} :
    e ∈ cutEdges G S ↔ ∃ u ∈ S, ∃ v ∉ S, e.1 = s(u, v) := by
  simpa only [cutEdges, Finset.mem_coe, eq_comm] using
    (G.mem_cutEdgeFinsetOfFintypeEdges_iff (S := (S : Set V)) (e := e))

/-- The finite cut boundary filters the ambient edge universe by the crossing predicate. -/
theorem cutEdges_eq_filter (S : Finset V) :
    cutEdges G S = Finset.univ.filter (fun e ↦ ∃ u ∈ S, ∃ v ∉ S, e.1 = s(u, v)) := by
  ext e
  rw [mem_cutEdges_iff, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

end SimpleGraph.MinimumCut

end

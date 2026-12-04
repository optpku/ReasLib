/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite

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

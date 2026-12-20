/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Proper edge labelings and line graph colorings

Each label of an edge labeling determines a subgraph with the edges of
that label and their endpoints. A labeling is proper when each of these
subgraphs is a matching. Proper edge labelings correspond to vertex
colorings of the line graph, where adjacency means that two distinct
edges share an endpoint.

The label classes have pairwise disjoint edge sets. In a finite graph, the
edges incident to a vertex have distinct labels in a proper labeling, so
the number of available labels is at least the maximum degree.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.12.
-/

public section

noncomputable section

open scoped BigOperators

universe u

namespace SimpleGraph

variable {V : Type u}

namespace EdgeLabeling

variable {G : SimpleGraph V}

/-- The `k`-th color class of an edge-labeling, viewed as a subgraph of `G` with exactly
the vertices incident to edges of that color. -/
abbrev labelSubgraph {K : Type*} (C : G.EdgeLabeling K) (k : K) :
    G.Subgraph where
  verts := {v : V | ∃ w, (C.labelGraph k).Adj v w}
  Adj := (C.labelGraph k).Adj
  adj_sub := fun h ↦ C.labelGraph_le h
  edge_vert := fun {_ w} h ↦ ⟨w, h⟩
  symm := (C.labelGraph k).symm

/-- Adjacency in the label subgraph is exactly adjacency in `G`
with the specified label. -/
lemma labelSubgraph_adj_iff {K : Type*} (C : G.EdgeLabeling K) {k : K} {v w : V} :
    (labelSubgraph C k).Adj v w ↔ ∃ h : G.Adj v w, C ⟨s(v, w), h⟩ = k := by
  exact EdgeLabeling.labelGraph_adj v w

/-- An edge-labeling is proper when each color class is a matching. -/
@[expose] def IsProper {K : Type*} (C : G.EdgeLabeling K) : Prop :=
  ∀ k, (labelSubgraph C k).IsMatching

/-- A proper edge-labeling separates adjacent vertices in the line
graph. -/
private lemma lineGraphColoring_valid {K : Type*} (C : G.EdgeLabeling K)
    (hC : IsProper C) :
    ∀ {e₁ e₂ : G.edgeSet}, G.lineGraph.Adj e₁ e₂ → C e₁ ≠ C e₂ := by
  intro e₁ e₂ hAdj
  -- Adjacent line-graph vertices correspond to incident edges in `G`, so one color would create
  -- two edges through the same vertex inside a matching color class.
  rcases (SimpleGraph.lineGraph_adj_iff_exists).1 hAdj with ⟨hne, v, hv₁, hv₂⟩
  intro hEq
  let w₁ : V := Sym2.Mem.other hv₁
  let w₂ : V := Sym2.Mem.other hv₂
  have hw₁ : v ∈ (e₁ : Sym2 V) := hv₁
  have hw₂ : v ∈ (e₂ : Sym2 V) := hv₂
  have he₁ : (e₁ : Sym2 V) = s(v, w₁) := by
    simp [w₁]
  have he₂ : (e₂ : Sym2 V) = s(v, w₂) := by
    simp [w₂]
  have hadj₁ : G.Adj v w₁ := by
    have hs : s(v, w₁) ∈ G.edgeSet := by
      rw [← he₁]
      exact e₁.2
    exact (G.mem_edgeSet).1 hs
  have hadj₂ : G.Adj v w₂ := by
    have hs : s(v, w₂) ∈ G.edgeSet := by
      rw [← he₂]
      exact e₂.2
    exact (G.mem_edgeSet).1 hs
  let edge₁ : G.edgeSet := ⟨s(v, w₁), (G.mem_edgeSet).2 hadj₁⟩
  let edge₂ : G.edgeSet := ⟨s(v, w₂), (G.mem_edgeSet).2 hadj₂⟩
  have hedge₁ : edge₁ = e₁ := by
    apply Subtype.ext
    exact he₁.symm
  have hedge₂ : edge₂ = e₂ := by
    apply Subtype.ext
    exact he₂.symm
  have hsub₁ : (labelSubgraph C (C e₁)).Adj v w₁ := by
    rw [labelSubgraph_adj_iff]
    refine ⟨hadj₁, ?_⟩
    simpa [edge₁] using congrArg C hedge₁
  have hsub₂ : (labelSubgraph C (C e₁)).Adj v w₂ := by
    rw [labelSubgraph_adj_iff]
    refine ⟨hadj₂, ?_⟩
    calc
      C edge₂ = C e₂ := by simpa [edge₂] using congrArg C hedge₂
      _ = C e₁ := hEq.symm
  have hMatch : (labelSubgraph C (C e₁)).IsMatching := hC (C e₁)
  have hw : w₁ = w₂ := hMatch.eq_of_adj_left hsub₁ hsub₂
  have he : e₁ = e₂ := by
    apply Subtype.ext
    rw [he₁, he₂, hw]
  exact hne he

/-- A proper edge labeling of `G` induces a coloring of its line graph
that assigns each edge its original label. -/
@[expose] def toLineGraphColoring {K : Type*} (C : G.EdgeLabeling K)
    (hC : IsProper C) : G.lineGraph.Coloring K :=
  SimpleGraph.Coloring.mk C (by exact lineGraphColoring_valid C hC)

/-- Every color class of a line-graph coloring is a matching in the
original graph. -/
private lemma labelSubgraph_isMatching_of_lineGraphColoring {K : Type*} (C : G.lineGraph.Coloring K)
    (k : K) :
    (labelSubgraph (fun e ↦ C e) k).IsMatching := by
  intro v hv
  -- A vertex belongs to the color class precisely when some `k`-colored edge meets it.
  change ∃ w, (labelSubgraph (fun e ↦ C e) k).Adj v w at hv
  rcases hv with ⟨w₀, hw₀⟩
  refine ⟨w₀, hw₀, ?_⟩
  intro w hw
  by_cases hEq : w = w₀
  · exact hEq
  · have hadj₀ : G.Adj v w₀ := (labelSubgraph (fun e ↦ C e) k).adj_sub hw₀
    have hadj : G.Adj v w := (labelSubgraph (fun e ↦ C e) k).adj_sub hw
    let e₀ : G.edgeSet := ⟨s(v, w₀), (G.mem_edgeSet).2 hadj₀⟩
    let e : G.edgeSet := ⟨s(v, w), (G.mem_edgeSet).2 hadj⟩
    have hLine : G.lineGraph.Adj e₀ e := by
      rw [SimpleGraph.lineGraph_adj_iff_exists]
      refine ⟨?_, v, ?_, ?_⟩
      · intro hEdge
        have hSym2 : s(v, w₀) = s(v, w) := by
          simpa [e₀, e] using (Subtype.ext_iff.mp hEdge)
        apply hEq
        exact (Sym2.congr_right.mp hSym2).symm
      · change v ∈ s(v, w₀)
        simp [hadj₀.ne]
      · change v ∈ s(v, w)
        simp [hadj.ne]
    have hk₀ : C e₀ = k := by
      rw [labelSubgraph_adj_iff (fun e : G.edgeSet ↦ C e)] at hw₀
      rcases hw₀ with ⟨_, hk₀⟩
      exact hk₀
    have hk : C e = k := by
      rw [labelSubgraph_adj_iff (fun e : G.edgeSet ↦ C e)] at hw
      rcases hw with ⟨_, hk⟩
      exact hk
    exact False.elim ((C.valid hLine) (hk₀.trans hk.symm))

/-- A coloring of the line graph is the same data as a proper edge-labeling of the original
graph. -/
lemma isProper_of_lineGraphColoring {K : Type*} (C : G.lineGraph.Coloring K) :
    IsProper (fun e ↦ C e) := by
  -- Each color class is a matching because two same-colored incident edges would violate the
  -- line-graph coloring condition.
  intro k
  exact labelSubgraph_isMatching_of_lineGraphColoring C k

/-- Distinct label subgraphs have disjoint edge sets. -/
lemma labelSubgraph_edgeSet_disjoint {K : Type*} (C : G.EdgeLabeling K) {c d : K}
    (hcd : c ≠ d) :
    Disjoint (labelSubgraph C c).edgeSet (labelSubgraph C d).edgeSet := by
  -- The label subgraphs keep exactly the edges of the corresponding label graphs.
  rw [Set.disjoint_left]
  intro e hec hed
  induction e using Sym2.inductionOn with
  | hf v w =>
      have hvc : (C.labelGraph c).Adj v w := by
        simpa [labelSubgraph] using (Subgraph.mem_edgeSet.1 hec)
      have hvd : (C.labelGraph d).Adj v w := by
        simpa [labelSubgraph] using (Subgraph.mem_edgeSet.1 hed)
      exact (SimpleGraph.disjoint_left.1
        (EdgeLabeling.pairwise_disjoint_labelGraph (C := C) hcd) v w hvc) hvd

variable [Fintype V] [DecidableRel G.Adj]

/-- Every proper edge-labeling of `G` uses at least `Δ(G)` colors,
because a vertex of maximum degree needs a different color on each incident edge. -/
lemma maxDegree_le_card_of_isProper {K : Type*} [Fintype K]
    (C : G.EdgeLabeling K) (hC : IsProper C) :
    G.maxDegree ≤ Fintype.card K := by
  rcases isEmpty_or_nonempty V with hV | hV
  · -- In the empty-vertex case the maximum degree is already zero.
    simp
  · rcases G.exists_maximal_degree_vertex with ⟨v, hv⟩
    let colorOfNeighbor : G.neighborSet v → K :=
      fun w ↦ C ⟨s(v, (w : V)), (G.mem_edgeSet).2 w.property⟩
    have colorOfNeighbor_injective : Function.Injective colorOfNeighbor := by
      intro w₁ w₂ hEq
      -- Two incident edges with the same color lie in the same matching color class.
      have hw₁ :
          (labelSubgraph C (colorOfNeighbor w₁)).Adj v (w₁ : V) := by
        change (C.labelGraph (colorOfNeighbor w₁)).Adj v (w₁ : V)
        exact (EdgeLabeling.labelGraph_adj v (w₁ : V)).2 ⟨w₁.property, rfl⟩
      have hw₂ :
          (labelSubgraph C (colorOfNeighbor w₁)).Adj v (w₂ : V) := by
        change (C.labelGraph (colorOfNeighbor w₁)).Adj v (w₂ : V)
        exact (EdgeLabeling.labelGraph_adj v (w₂ : V)).2 ⟨w₂.property, hEq.symm⟩
      have hMatch :
          (labelSubgraph C (colorOfNeighbor w₁)).IsMatching :=
        hC _
      exact Subtype.ext (hMatch.eq_of_adj_left hw₁ hw₂)
    -- Injecting the neighbors of `v` into the family gives the desired degree bound.
    calc
      G.maxDegree = Fintype.card (G.neighborSet v) := by
        rw [hv, card_neighborSet_eq_degree]
      _ ≤ Fintype.card K := Fintype.card_le_of_injective colorOfNeighbor colorOfNeighbor_injective

end EdgeLabeling

variable (G : SimpleGraph V)

/-- Proper edge-labelings of `G` with `n` colors are exactly `n`-colorings of the line graph. -/
lemma lineGraph_colorable_iff {n : ℕ} :
    G.lineGraph.Colorable n ↔ ∃ C : G.EdgeLabeling (Fin n), C.IsProper := by
  constructor
  · rintro ⟨C⟩
    exact ⟨fun e ↦ C e, EdgeLabeling.isProper_of_lineGraphColoring C⟩
  · rintro ⟨C, hC⟩
    exact ⟨C.toLineGraphColoring hC⟩

end SimpleGraph

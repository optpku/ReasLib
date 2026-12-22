/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.MatchingPolytope.Constraints
import ReasLib.Optimization.IntegerProgramming.MatchingPolytope.Perfect
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Edmonds' matching polytope theorem

For a finite simple graph, the convex hull of matching incidence vectors is
exactly the set of nonnegative edge weights with incident weight at most one at
each vertex and weight at most `(|U| - 1) / 2` inside each odd vertex set
`U`. To obtain a convex decomposition of a feasible vector, the proof lifts
it to a graph with two copies of each vertex and joins the copies by edges
carrying the unused incident weight. A decomposition into perfect matchings
of the doubled graph projects to a decomposition into matchings of the original
graph.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.4.4.
-/

public section

noncomputable section

open scoped BigOperators Classical

namespace SimpleGraph

universe u

variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- Integral extreme points of the matching constraint set are already
matching generators, hence lie in the matching polytope. -/
private lemma mem_matchingPolytope_of_integer_constraintExtreme
    {x : G.edgeSet → ℝ}
    (hx : x ∈ (matchingConstraintSet G).extremePoints ℝ)
    (hxInt : x ∈ Set.range (fun z : G.edgeSet → ℤ ↦ Int.cast ∘ z)) :
    x ∈ matchingIncidencePolytope G := by
  rcases exists_matching_of_mem_constraints_of_integer
      (G := G) (extremePoints_subset hx) hxInt with ⟨M, hM, rfl⟩
  rw [SimpleGraph.matchingIncidencePolytope]
  exact subset_convexHull ℝ _ ⟨M, hM, rfl⟩

/-- If every nonintegral extreme point of the matching constraint set lies in the
matching polytope, then the whole constraint set lies in that polytope. -/
private lemma constraints_subset_matchingPolytope_of_nonintegerExtreme
    (hNonInt :
      ∀ {x : G.edgeSet → ℝ},
        x ∈ (matchingConstraintSet G).extremePoints ℝ →
          x ∉ Set.range (fun z : G.edgeSet → ℤ ↦ Int.cast ∘ z) →
            x ∈ matchingIncidencePolytope G) :
    matchingConstraintSet G ⊆ matchingIncidencePolytope G := by
  intro x hx
  have hclosure :
      closure (convexHull ℝ ((matchingConstraintSet G).extremePoints ℝ)) =
        matchingConstraintSet G := by
    exact closure_convexHull_extremePoints
      (isCompact_matchingConstraintSet (G := G))
      (convex_matchingConstraintSet (G := G))
  have hxClosure :
      x ∈ closure (convexHull ℝ ((matchingConstraintSet G).extremePoints ℝ)) := by
    -- Krein–Milman identifies the compact convex constraint set with the closed convex
    -- hull of its extreme points.
    simpa [hclosure] using hx
  have hExtremeSubset :
      (matchingConstraintSet G).extremePoints ℝ ⊆ matchingIncidencePolytope G := by
    intro y hy
    by_cases hyInt : y ∈ Set.range (fun z : G.edgeSet → ℤ ↦ Int.cast ∘ z)
    · exact mem_matchingPolytope_of_integer_constraintExtreme
        (G := G) hy hyInt
    · exact hNonInt hy hyInt
  have hHullSubset :
      convexHull ℝ ((matchingConstraintSet G).extremePoints ℝ) ⊆ matchingIncidencePolytope G := by
    -- The matching polytope is convex by construction as a convex hull.
    refine convexHull_min hExtremeSubset ?_
    rw [SimpleGraph.matchingIncidencePolytope]
    exact convex_convexHull ℝ _
  have hxClosurePoly : x ∈ closure (matchingIncidencePolytope G) := by
    exact (closure_mono hHullSubset) hxClosure
  -- Compactness of the matching polytope removes the closure at the end of the argument.
  simpa [(isCompact_matchingIncidencePolytope (G := G)).isClosed.closure_eq] using hxClosurePoly

/-- The doubled graph has two copies of `G`, together with a
vertical edge joining each vertex to its copy. -/
private def doubleCoverAdj : (V ⊕ V) → (V ⊕ V) → Prop
  | Sum.inl u, Sum.inl v => G.Adj u v
  | Sum.inr u, Sum.inr v => G.Adj u v
  | Sum.inl u, Sum.inr v => u = v
  | Sum.inr u, Sum.inl v => u = v

omit [Fintype V] in
/-- The doubled-graph adjacency is symmetric. -/
private lemma doubleCoverAdj_symm : Std.Symm (doubleCoverAdj (G := G)) := by
  constructor
  intro a b hab
  cases a <;> cases b <;> simpa [doubleCoverAdj] using hab.symm

omit [Fintype V] in
/-- The doubled-graph adjacency has no loops. -/
private lemma doubleCoverAdj_loopless : Std.Irrefl (doubleCoverAdj (G := G)) := by
  refine ⟨fun a ↦ ?_⟩
  cases a <;> simp [doubleCoverAdj]

/-- Two copies of `G` joined by an edge between the two copies of each vertex. -/
private def doubleCoverGraph : SimpleGraph (V ⊕ V) :=
  { Adj := doubleCoverAdj (G := G)
    symm := doubleCoverAdj_symm (G := G)
    loopless := doubleCoverAdj_loopless (G := G) }

/-- The source incidence mass at a vertex for an edge vector on `G`. -/
private def sourceIncidenceSum (x : G.edgeSet → ℝ) (v : V) : ℝ :=
  (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x

/-- On the incidence vector of a matching, the source incidence sum at
`v` is the indicator that `v` is covered by the matching. -/
private lemma sourceIncidenceSum_matching_eq_indicator
    {M : G.Subgraph} (hM : M.IsMatching) (v : V) :
    sourceIncidenceSum (G := G) (M.edgeIncidenceVector ℝ) v =
      if v ∈ M.verts then 1 else 0 := by
  -- Covered vertices contribute one matching edge, while uncovered vertices contribute none.
  by_cases hv : v ∈ M.verts
  · rw [sourceIncidenceSum, ite_eq_left hv]
    exact matchingIncidenceSum_eq_one_of_mem_verts (G := G) hM hv
  · rw [sourceIncidenceSum, ite_eq_right hv]
    exact Subgraph.edgeIncidenceSum_eq_zero_of_notMem_verts (G := G) (M := M) hv

omit [Fintype V] in
/-- The lower horizontal copy of a source edge is an edge of the doubled
graph. -/
private lemma mem_doubleCoverGraph_edgeSet_lower (e : G.edgeSet) :
    s(Sum.inl e.1.out.1, Sum.inl e.1.out.2) ∈ (doubleCoverGraph G).edgeSet := by
  have hSource : G.Adj e.1.out.1 e.1.out.2 := by
    exact
      (SimpleGraph.mem_edgeSet (G := G) (v := e.1.out.1) (w := e.1.out.2)).1 <| by
        simp [e.1.out_eq]
  exact
    (SimpleGraph.mem_edgeSet (G := doubleCoverGraph G)
      (v := Sum.inl e.1.out.1) (w := Sum.inl e.1.out.2)).2 <| by
        simpa [doubleCoverGraph, doubleCoverAdj] using hSource

omit [Fintype V] in
/-- The upper horizontal copy of a source edge is an edge of the doubled
graph. -/
private lemma mem_doubleCoverGraph_edgeSet_upper (e : G.edgeSet) :
    s(Sum.inr e.1.out.1, Sum.inr e.1.out.2) ∈ (doubleCoverGraph G).edgeSet := by
  have hSource : G.Adj e.1.out.1 e.1.out.2 := by
    exact
      (SimpleGraph.mem_edgeSet (G := G) (v := e.1.out.1) (w := e.1.out.2)).1 <| by
        simp [e.1.out_eq]
  exact
    (SimpleGraph.mem_edgeSet (G := doubleCoverGraph G)
      (v := Sum.inr e.1.out.1) (w := Sum.inr e.1.out.2)).2 <| by
        simpa [doubleCoverGraph, doubleCoverAdj] using hSource

omit [Fintype V] in
/-- The vertical edge joining a vertex to its copy is an edge of the
doubled graph. -/
private lemma mem_doubleCoverGraph_edgeSet_vertical (v : V) :
    s(Sum.inl v, Sum.inr v) ∈ (doubleCoverGraph G).edgeSet := by
  exact
    (SimpleGraph.mem_edgeSet (G := doubleCoverGraph G) (v := Sum.inl v) (w := Sum.inr v)).2 <| by
      simp [doubleCoverGraph, doubleCoverAdj]

/-- The lower horizontal source edge, regarded inside the doubled
graph. -/
private def doubleCoverLowerEdge (e : G.edgeSet) : (doubleCoverGraph G).edgeSet :=
  ⟨s(Sum.inl e.1.out.1, Sum.inl e.1.out.2), mem_doubleCoverGraph_edgeSet_lower (G := G) e⟩

/-- The upper horizontal source edge, regarded inside the doubled
graph. -/
private def doubleCoverUpperEdge (e : G.edgeSet) : (doubleCoverGraph G).edgeSet :=
  ⟨s(Sum.inr e.1.out.1, Sum.inr e.1.out.2), mem_doubleCoverGraph_edgeSet_upper (G := G) e⟩

/-- The vertical source edge, regarded inside the doubled graph. -/
private def doubleCoverVerticalEdge (v : V) : (doubleCoverGraph G).edgeSet :=
  ⟨s(Sum.inl v, Sum.inr v), mem_doubleCoverGraph_edgeSet_vertical (G := G) v⟩

omit [Fintype V] in
/-- The lower-copy edge constructor is exactly `Sym2.map Sum.inl` on
the underlying source edge. -/
private lemma coe_doubleCoverLowerEdge_eq_map (e : G.edgeSet) :
    ((doubleCoverLowerEdge (G := G) e : (doubleCoverGraph G).edgeSet) : Sym2 (V ⊕ V)) =
      Sym2.map Sum.inl (e : Sym2 V) := by
  -- Rewrite the named lower edge through the canonical endpoint presentation of `e`.
  calc
    ((doubleCoverLowerEdge (G := G) e : (doubleCoverGraph G).edgeSet) : Sym2 (V ⊕ V)) =
        s(Sum.inl e.1.out.1, Sum.inl e.1.out.2) := by
          rfl
    _ = Sym2.map Sum.inl (s(e.1.out.1, e.1.out.2)) := by
          rw [Sym2.map_mk]
    _ = Sym2.map Sum.inl (e : Sym2 V) := by
          exact congrArg (fun z : Sym2 V ↦ Sym2.map Sum.inl z) e.1.out_eq

omit [Fintype V] in
/-- The upper-copy edge constructor is exactly `Sym2.map Sum.inr` on
the underlying source edge. -/
private lemma coe_doubleCoverUpperEdge_eq_map (e : G.edgeSet) :
    ((doubleCoverUpperEdge (G := G) e : (doubleCoverGraph G).edgeSet) : Sym2 (V ⊕ V)) =
      Sym2.map Sum.inr (e : Sym2 V) := by
  -- Rewrite the named upper edge through the canonical endpoint presentation of `e`.
  calc
    ((doubleCoverUpperEdge (G := G) e : (doubleCoverGraph G).edgeSet) : Sym2 (V ⊕ V)) =
        s(Sum.inr e.1.out.1, Sum.inr e.1.out.2) := by
          rfl
    _ = Sym2.map Sum.inr (s(e.1.out.1, e.1.out.2)) := by
          rw [Sym2.map_mk]
    _ = Sym2.map Sum.inr (e : Sym2 V) := by
          exact congrArg (fun z : Sym2 V ↦ Sym2.map Sum.inr z) e.1.out_eq

omit [Fintype V] in
/-- The named vertical doubled edge agrees with the raw mixed doubled
edge built from a source vertex and its copy. -/
private lemma doubleCoverVerticalEdge_eq_mk (v : V) :
    doubleCoverVerticalEdge (G := G) v =
      (⟨s(Sum.inl v, Sum.inr v), mem_doubleCoverGraph_edgeSet_vertical (G := G) v⟩ :
        (doubleCoverGraph G).edgeSet) := by
  -- The named vertical edge is definitionally the raw mixed edge above `v`.
  rfl

omit [Fintype V] in
/-- The named lower doubled edge agrees with the raw horizontal doubled
edge built from the same adjacent source endpoints. -/
private lemma doubleCoverLowerEdge_eq_mk {u v : V} (h : G.Adj u v) :
    doubleCoverLowerEdge (G := G)
        (⟨s(u, v), (SimpleGraph.mem_edgeSet (G := G) (v := u) (w := v)).2 h⟩ : G.edgeSet) =
      (⟨s(Sum.inl u, Sum.inl v),
        (SimpleGraph.mem_edgeSet (G := doubleCoverGraph G) (v := Sum.inl u) (w := Sum.inl v)).2
          (by simpa [doubleCoverGraph, doubleCoverAdj] using h)⟩ :
        (doubleCoverGraph G).edgeSet) := by
  let e : G.edgeSet := ⟨s(u, v), (SimpleGraph.mem_edgeSet (G := G) (v := u) (w := v)).2 h⟩
  -- Compare the two doubled edges on their underlying `Sym2` values.
  apply Subtype.ext
  calc
    ((doubleCoverLowerEdge (G := G) e : (doubleCoverGraph G).edgeSet) : Sym2 (V ⊕ V)) =
        Sym2.map Sum.inl (e : Sym2 V) := by
          exact coe_doubleCoverLowerEdge_eq_map (G := G) e
    _ = s(Sum.inl u, Sum.inl v) := by
          simp [e, Sym2.map_mk]
    _ =
        ((⟨s(Sum.inl u, Sum.inl v),
            (SimpleGraph.mem_edgeSet (G := doubleCoverGraph G) (v := Sum.inl u)
              (w := Sum.inl v)).2 (by simpa [doubleCoverGraph, doubleCoverAdj] using h)⟩ :
            (doubleCoverGraph G).edgeSet) : Sym2 (V ⊕ V)) := by
          rfl

omit [Fintype V] in
/-- The named upper doubled edge agrees with the raw horizontal doubled
edge built from the same adjacent source endpoints. -/
private lemma doubleCoverUpperEdge_eq_mk {u v : V} (h : G.Adj u v) :
    doubleCoverUpperEdge (G := G)
        (⟨s(u, v), (SimpleGraph.mem_edgeSet (G := G) (v := u) (w := v)).2 h⟩ : G.edgeSet) =
      (⟨s(Sum.inr u, Sum.inr v),
        (SimpleGraph.mem_edgeSet (G := doubleCoverGraph G) (v := Sum.inr u) (w := Sum.inr v)).2
          (by simpa [doubleCoverGraph, doubleCoverAdj] using h)⟩ :
        (doubleCoverGraph G).edgeSet) := by
  let e : G.edgeSet := ⟨s(u, v), (SimpleGraph.mem_edgeSet (G := G) (v := u) (w := v)).2 h⟩
  -- Compare the two doubled edges on their underlying `Sym2` values.
  apply Subtype.ext
  calc
    ((doubleCoverUpperEdge (G := G) e : (doubleCoverGraph G).edgeSet) : Sym2 (V ⊕ V)) =
        Sym2.map Sum.inr (e : Sym2 V) := by
          exact coe_doubleCoverUpperEdge_eq_map (G := G) e
    _ = s(Sum.inr u, Sum.inr v) := by
          simp [e, Sym2.map_mk]
    _ =
        ((⟨s(Sum.inr u, Sum.inr v),
            (SimpleGraph.mem_edgeSet (G := doubleCoverGraph G) (v := Sum.inr u)
              (w := Sum.inr v)).2 (by simpa [doubleCoverGraph, doubleCoverAdj] using h)⟩ :
            (doubleCoverGraph G).edgeSet) : Sym2 (V ⊕ V)) := by
          rfl

omit [Fintype V] in
/-- Every edge of the doubled graph is either a lower copy, an upper
copy, or the vertical edge above some source vertex. -/
private lemma doubleCoverEdge_cases
    (e : (doubleCoverGraph G).edgeSet) :
    (∃ e₀ : G.edgeSet, e = doubleCoverLowerEdge (G := G) e₀) ∨
      (∃ e₀ : G.edgeSet, e = doubleCoverUpperEdge (G := G) e₀) ∨
      (∃ v : V, e = doubleCoverVerticalEdge (G := G) v) := by
  rcases e with ⟨e, he⟩
  have heAdj : (doubleCoverGraph G).Adj e.out.1 e.out.2 := by
    exact
      (SimpleGraph.mem_edgeSet (G := doubleCoverGraph G) (v := e.out.1) (w := e.out.2)).1 <| by
        simpa [e.out_eq] using he
  -- Split by the two doubled endpoints; each adjacency pattern gives one of the three edge types.
  cases h₁ : e.out.1 with
  | inl u =>
      cases h₂ : e.out.2 with
      | inl v =>
          left
          refine ⟨⟨s(u, v), (SimpleGraph.mem_edgeSet (G := G) (v := u) (w := v)).2 ?_⟩, ?_⟩
          · simpa [doubleCoverGraph, doubleCoverAdj, h₁, h₂] using heAdj
          · apply Subtype.ext
            calc
              e = s(e.out.1, e.out.2) := by
                exact e.out_eq.symm
              _ = s(Sum.inl u, Sum.inl v) := by
                rw [h₁, h₂]
              _ = ((doubleCoverLowerEdge (G := G)
                    (⟨s(u, v), (SimpleGraph.mem_edgeSet (G := G) (v := u) (w := v)).2
                      (by simpa [doubleCoverGraph, doubleCoverAdj, h₁, h₂] using heAdj)⟩ :
                      G.edgeSet) : (doubleCoverGraph G).edgeSet) : Sym2 (V ⊕ V)) := by
                    simpa using congrArg
                      (fun z : (doubleCoverGraph G).edgeSet ↦ (z : Sym2 (V ⊕ V)))
                      (doubleCoverLowerEdge_eq_mk (G := G)
                        (h := by simpa [doubleCoverGraph, doubleCoverAdj, h₁, h₂] using heAdj)).symm
      | inr v =>
          right
          right
          have huv : u = v := by
            simpa [doubleCoverGraph, doubleCoverAdj, h₁, h₂] using heAdj
          subst huv
          refine ⟨u, ?_⟩
          apply Subtype.ext
          calc
            e = s(e.out.1, e.out.2) := by
              exact e.out_eq.symm
            _ = s(Sum.inl u, Sum.inr u) := by
              rw [h₁, h₂]
            _ = ((doubleCoverVerticalEdge (G := G) u : (doubleCoverGraph G).edgeSet) :
                  Sym2 (V ⊕ V)) := by
                  rfl
  | inr u =>
      cases h₂ : e.out.2 with
      | inl v =>
          right
          right
          have huv : u = v := by
            simpa [doubleCoverGraph, doubleCoverAdj, h₁, h₂] using heAdj
          subst huv
          refine ⟨u, ?_⟩
          apply Subtype.ext
          calc
            e = s(e.out.1, e.out.2) := by
              exact e.out_eq.symm
            _ = s(Sum.inr u, Sum.inl u) := by
              rw [h₁, h₂]
            _ = s(Sum.inl u, Sum.inr u) := by
              rw [Sym2.eq_swap]
            _ = ((doubleCoverVerticalEdge (G := G) u : (doubleCoverGraph G).edgeSet) :
                  Sym2 (V ⊕ V)) := by
                  rfl
      | inr v =>
          right
          left
          refine ⟨⟨s(u, v), (SimpleGraph.mem_edgeSet (G := G) (v := u) (w := v)).2 ?_⟩, ?_⟩
          · simpa [doubleCoverGraph, doubleCoverAdj, h₁, h₂] using heAdj
          · apply Subtype.ext
            calc
              e = s(e.out.1, e.out.2) := by
                exact e.out_eq.symm
              _ = s(Sum.inr u, Sum.inr v) := by
                rw [h₁, h₂]
              _ = ((doubleCoverUpperEdge (G := G)
                    (⟨s(u, v), (SimpleGraph.mem_edgeSet (G := G) (v := u) (w := v)).2
                      (by simpa [doubleCoverGraph, doubleCoverAdj, h₁, h₂] using heAdj)⟩ :
                      G.edgeSet) : (doubleCoverGraph G).edgeSet) : Sym2 (V ⊕ V)) := by
                    simpa using congrArg
                      (fun z : (doubleCoverGraph G).edgeSet ↦ (z : Sym2 (V ⊕ V)))
                      (doubleCoverUpperEdge_eq_mk (G := G)
                        (h := by simpa [doubleCoverGraph, doubleCoverAdj, h₁, h₂] using heAdj)).symm

omit [Fintype V] in
/-- If a doubled edge has lower-copy endpoints `u` and `v`, then
`u` and `v` are adjacent in the source graph. -/
private lemma sourceAdj_of_doubleCover_out_inl (e : (doubleCoverGraph G).edgeSet) {u v : V}
    (hfst : e.1.out.1 = Sum.inl u) (hsnd : e.1.out.2 = Sum.inl v) :
    G.Adj u v := by
  have hEdge : (doubleCoverGraph G).Adj e.1.out.1 e.1.out.2 :=
    (SimpleGraph.mem_edgeSet (G := doubleCoverGraph G) (v := e.1.out.1) (w := e.1.out.2)).1 <| by
      simp [e.1.out_eq]
  have hDouble : (doubleCoverGraph G).Adj (Sum.inl u) (Sum.inl v) := by
    simpa [hfst, hsnd] using hEdge
  simpa [doubleCoverGraph, doubleCoverAdj] using hDouble

omit [Fintype V] in
/-- If a doubled edge has upper-copy endpoints `u` and `v`, then
`u` and `v` are adjacent in the source graph. -/
private lemma sourceAdj_of_doubleCover_out_inr (e : (doubleCoverGraph G).edgeSet) {u v : V}
    (hfst : e.1.out.1 = Sum.inr u) (hsnd : e.1.out.2 = Sum.inr v) :
    G.Adj u v := by
  have hEdge : (doubleCoverGraph G).Adj e.1.out.1 e.1.out.2 :=
    (SimpleGraph.mem_edgeSet (G := doubleCoverGraph G) (v := e.1.out.1) (w := e.1.out.2)).1 <| by
      simp [e.1.out_eq]
  have hDouble : (doubleCoverGraph G).Adj (Sum.inr u) (Sum.inr v) := by
    simpa [hfst, hsnd] using hEdge
  simpa [doubleCoverGraph, doubleCoverAdj] using hDouble

omit [Fintype V] in
/-- A doubled edge whose `Sym2.out` pair lies in the lower copy
comes from the corresponding source edge of `G`. -/
private lemma sourceAdj_of_doubleCover_out_eq_inl (e : (doubleCoverGraph G).edgeSet) {u v : V}
    (hout : e.1.out = (Sum.inl u, Sum.inl v)) :
    G.Adj u v := by
  exact
    sourceAdj_of_doubleCover_out_inl (G := G) e
      (by simpa using congrArg Prod.fst hout)
      (by simpa using congrArg Prod.snd hout)

omit [Fintype V] in
/-- A doubled edge whose `Sym2.out` pair lies in the upper copy
comes from the corresponding source edge of `G`. -/
private lemma sourceAdj_of_doubleCover_out_eq_inr (e : (doubleCoverGraph G).edgeSet) {u v : V}
    (hout : e.1.out = (Sum.inr u, Sum.inr v)) :
    G.Adj u v := by
  exact
    sourceAdj_of_doubleCover_out_inr (G := G) e
      (by simpa using congrArg Prod.fst hout)
      (by simpa using congrArg Prod.snd hout)

/-- The doubled-cover lift copies source edges to both
horizontal layers and places the residual degree on the vertical edge above each vertex. -/
private def doubleCoverLift (x : G.edgeSet → ℝ) : (doubleCoverGraph G).edgeSet → ℝ :=
  fun e =>
    match hout : e.1.out with
    | (Sum.inl u, Sum.inl v) =>
        x ⟨s(u, v), (SimpleGraph.mem_edgeSet (G := G) (v := u) (w := v)).2 <|
            sourceAdj_of_doubleCover_out_eq_inl (G := G) e hout⟩
    | (Sum.inr u, Sum.inr v) =>
        x ⟨s(u, v), (SimpleGraph.mem_edgeSet (G := G) (v := u) (w := v)).2 <|
            sourceAdj_of_doubleCover_out_eq_inr (G := G) e hout⟩
    | (Sum.inl u, Sum.inr _) => 1 - sourceIncidenceSum (G := G) x u
    | (Sum.inr _, Sum.inl v) => 1 - sourceIncidenceSum (G := G) x v

/-- `doubleCoverLift` reads a lower-copy edge by the corresponding
source coordinate when the `Sym2.out` pair is fixed. -/
private lemma doubleCoverLift_eq_of_out_eq_inl
    (x : G.edgeSet → ℝ) (e : (doubleCoverGraph G).edgeSet) {u v : V}
    (hout : e.1.out = (Sum.inl u, Sum.inl v)) :
    doubleCoverLift (G := G) x e =
      x ⟨s(u, v), (SimpleGraph.mem_edgeSet (G := G) (v := u) (w := v)).2 <|
          sourceAdj_of_doubleCover_out_eq_inl (G := G) e hout⟩ := by
  unfold doubleCoverLift
  split <;> rename_i a b h <;> rw [hout] at h <;> cases h
  rfl

/-- `doubleCoverLift` reads an upper-copy edge by the corresponding
source coordinate when the `Sym2.out` pair is fixed. -/
private lemma doubleCoverLift_eq_of_out_eq_inr
    (x : G.edgeSet → ℝ) (e : (doubleCoverGraph G).edgeSet) {u v : V}
    (hout : e.1.out = (Sum.inr u, Sum.inr v)) :
    doubleCoverLift (G := G) x e =
      x ⟨s(u, v), (SimpleGraph.mem_edgeSet (G := G) (v := u) (w := v)).2 <|
          sourceAdj_of_doubleCover_out_eq_inr (G := G) e hout⟩ := by
  unfold doubleCoverLift
  split <;> rename_i a b h <;> rw [hout] at h <;> cases h
  rfl

/-- On a mixed edge whose `Sym2.out` pair starts in the lower copy,
`doubleCoverLift` stores the residual slack at that lower vertex. -/
private lemma doubleCoverLift_eq_of_out_eq_mixed_left
    (x : G.edgeSet → ℝ) (e : (doubleCoverGraph G).edgeSet) {u v : V}
    (hout : e.1.out = (Sum.inl u, Sum.inr v)) :
    doubleCoverLift (G := G) x e = 1 - sourceIncidenceSum (G := G) x u := by
  unfold doubleCoverLift
  split <;> rename_i a b h <;> rw [hout] at h <;> cases h
  rfl

/-- On a mixed edge whose `Sym2.out` pair starts in the upper copy,
`doubleCoverLift` stores the residual slack at that lower endpoint. -/
private lemma doubleCoverLift_eq_of_out_eq_mixed_right
    (x : G.edgeSet → ℝ) (e : (doubleCoverGraph G).edgeSet) {u v : V}
    (hout : e.1.out = (Sum.inr u, Sum.inl v)) :
    doubleCoverLift (G := G) x e = 1 - sourceIncidenceSum (G := G) x v := by
  unfold doubleCoverLift
  split <;> rename_i a b h <;> rw [hout] at h <;> cases h
  rfl

/-- If a `Sym2` value is written as `s(a, b)`, then its canonical
`out` pair is either `(a, b)` or `(b, a)`. -/
private lemma sym2Out_eq_pair_or_swap {α : Type*} [DecidableEq α]
    (z : Sym2 α) (a b : α) (hz : z = s(a, b)) :
    z.out = (a, b) ∨ z.out = (b, a) := by
  have hz' : s(z.out.1, z.out.2) = s(a, b) := by
    calc
      s(z.out.1, z.out.2) = z := z.out_eq
      _ = s(a, b) := hz
  rw [Sym2.eq_iff] at hz'
  rcases hz' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl (Prod.ext h₁ h₂)
  · exact Or.inr (Prod.ext h₁ h₂)

/-- The doubled lift on a raw lower horizontal doubled edge is the
source coordinate of the corresponding source edge. -/
private lemma doubleCoverLift_lowerEdge_eq_mk (x : G.edgeSet → ℝ) {u v : V} (h : G.Adj u v) :
    doubleCoverLift (G := G) x
      (⟨s(Sum.inl u, Sum.inl v),
        (SimpleGraph.mem_edgeSet (G := doubleCoverGraph G) (v := Sum.inl u) (w := Sum.inl v)).2
          (by simpa [doubleCoverGraph, doubleCoverAdj] using h)⟩ :
        (doubleCoverGraph G).edgeSet) =
      x (⟨s(u, v), (SimpleGraph.mem_edgeSet (G := G) (v := u) (w := v)).2 h⟩ : G.edgeSet) := by
  let eDouble : (doubleCoverGraph G).edgeSet :=
    (⟨s(Sum.inl u, Sum.inl v),
      (SimpleGraph.mem_edgeSet (G := doubleCoverGraph G) (v := Sum.inl u) (w := Sum.inl v)).2
        (by simpa [doubleCoverGraph, doubleCoverAdj] using h)⟩ :
      (doubleCoverGraph G).edgeSet)
  have hout :
      ((eDouble : (doubleCoverGraph G).edgeSet) : Sym2 (V ⊕ V)).out = (Sum.inl u, Sum.inl v) ∨
        ((eDouble : (doubleCoverGraph G).edgeSet) : Sym2 (V ⊕ V)).out = (Sum.inl v, Sum.inl u) := by
    -- The canonical `Sym2.out` pair of the raw lower edge can only differ by swapping endpoints.
    simpa [eDouble] using
      sym2Out_eq_pair_or_swap (z := ((eDouble : (doubleCoverGraph G).edgeSet) : Sym2 (V ⊕ V)))
        (a := Sum.inl u) (b := Sum.inl v) rfl
  -- Reduce `doubleCoverLift` in the two possible endpoint orders delivered by `Sym2.out`.
  rcases hout with hpair | hswap
  · simpa [eDouble] using
      doubleCoverLift_eq_of_out_eq_inl (G := G) (x := x) (e := eDouble) (u := u) (v := v) hpair
  · simpa [eDouble, Sym2.eq_swap] using
      doubleCoverLift_eq_of_out_eq_inl (G := G) (x := x) (e := eDouble) (u := v) (v := u) hswap

/-- The doubled lift on a raw upper horizontal doubled edge is the
source coordinate of the corresponding source edge. -/
private lemma doubleCoverLift_upperEdge_eq_mk (x : G.edgeSet → ℝ) {u v : V} (h : G.Adj u v) :
    doubleCoverLift (G := G) x
      (⟨s(Sum.inr u, Sum.inr v),
        (SimpleGraph.mem_edgeSet (G := doubleCoverGraph G) (v := Sum.inr u) (w := Sum.inr v)).2
          (by simpa [doubleCoverGraph, doubleCoverAdj] using h)⟩ :
        (doubleCoverGraph G).edgeSet) =
      x (⟨s(u, v), (SimpleGraph.mem_edgeSet (G := G) (v := u) (w := v)).2 h⟩ : G.edgeSet) := by
  let eDouble : (doubleCoverGraph G).edgeSet :=
    (⟨s(Sum.inr u, Sum.inr v),
      (SimpleGraph.mem_edgeSet (G := doubleCoverGraph G) (v := Sum.inr u) (w := Sum.inr v)).2
        (by simpa [doubleCoverGraph, doubleCoverAdj] using h)⟩ :
      (doubleCoverGraph G).edgeSet)
  have hout :
      ((eDouble : (doubleCoverGraph G).edgeSet) : Sym2 (V ⊕ V)).out = (Sum.inr u, Sum.inr v) ∨
        ((eDouble : (doubleCoverGraph G).edgeSet) : Sym2 (V ⊕ V)).out = (Sum.inr v, Sum.inr u) := by
    -- The canonical `Sym2.out` pair of the raw upper edge can only differ by swapping endpoints.
    simpa [eDouble] using
      sym2Out_eq_pair_or_swap (z := ((eDouble : (doubleCoverGraph G).edgeSet) : Sym2 (V ⊕ V)))
        (a := Sum.inr u) (b := Sum.inr v) rfl
  -- Reduce `doubleCoverLift` in the two possible endpoint orders delivered by `Sym2.out`.
  rcases hout with hpair | hswap
  · simpa [eDouble] using
      doubleCoverLift_eq_of_out_eq_inr (G := G) (x := x) (e := eDouble) (u := u) (v := v) hpair
  · simpa [eDouble, Sym2.eq_swap] using
      doubleCoverLift_eq_of_out_eq_inr (G := G) (x := x) (e := eDouble) (u := v) (v := u) hswap

/-- On the lower horizontal copy of a source edge, the doubled lift
recovers the original source coordinate. -/
private lemma doubleCoverLift_lowerEdge
    (x : G.edgeSet → ℝ) (e : G.edgeSet) :
    doubleCoverLift (G := G) x (doubleCoverLowerEdge (G := G) e) = x e := by
  have hadj : G.Adj e.1.out.1 e.1.out.2 := by
    -- The canonical endpoints of `e` are adjacent in the source graph.
    exact
      (SimpleGraph.mem_edgeSet (G := G) (v := e.1.out.1) (w := e.1.out.2)).1 <| by
        simp [e.1.out_eq]
  have hsource :
      (⟨s(e.1.out.1, e.1.out.2), (SimpleGraph.mem_edgeSet (G := G)
        (v := e.1.out.1) (w := e.1.out.2)).2 hadj⟩ : G.edgeSet) = e := by
    -- The raw source edge above the canonical endpoints is exactly `e`.
    apply Subtype.ext
    exact e.1.out_eq
  -- Reduce the named lower edge to the explicit raw lower edge above the canonical endpoints.
  rw [← hsource]
  simpa [doubleCoverLowerEdge_eq_mk (G := G) hadj] using
    doubleCoverLift_lowerEdge_eq_mk (G := G) (x := x) hadj

/-- On the upper horizontal copy of a source edge, the doubled lift
again recovers the original source coordinate. -/
private lemma doubleCoverLift_upperEdge
    (x : G.edgeSet → ℝ) (e : G.edgeSet) :
    doubleCoverLift (G := G) x (doubleCoverUpperEdge (G := G) e) = x e := by
  have hadj : G.Adj e.1.out.1 e.1.out.2 := by
    -- The canonical endpoints of `e` are adjacent in the source graph.
    exact
      (SimpleGraph.mem_edgeSet (G := G) (v := e.1.out.1) (w := e.1.out.2)).1 <| by
        simp [e.1.out_eq]
  have hsource :
      (⟨s(e.1.out.1, e.1.out.2), (SimpleGraph.mem_edgeSet (G := G)
        (v := e.1.out.1) (w := e.1.out.2)).2 hadj⟩ : G.edgeSet) = e := by
    -- The raw source edge above the canonical endpoints is exactly `e`.
    apply Subtype.ext
    exact e.1.out_eq
  -- Reduce the named upper edge to the explicit raw upper edge above the canonical endpoints.
  rw [← hsource]
  simpa [doubleCoverUpperEdge_eq_mk (G := G) hadj] using
    doubleCoverLift_upperEdge_eq_mk (G := G) (x := x) hadj

/-- The raw mixed doubled edge `⟨s(Sum.inl v, Sum.inr v), _⟩` evaluates
under `doubleCoverLift` to the residual source incidence slack at `v`. -/
private lemma doubleCoverLift_verticalEdge_rawEval
    (x : G.edgeSet → ℝ) (v : V) :
    doubleCoverLift (G := G) x
      (⟨s(Sum.inl v, Sum.inr v), mem_doubleCoverGraph_edgeSet_vertical (G := G) v⟩ :
        (doubleCoverGraph G).edgeSet) =
      1 - sourceIncidenceSum (G := G) x v := by
  let eDouble : (doubleCoverGraph G).edgeSet :=
    (⟨s(Sum.inl v, Sum.inr v), mem_doubleCoverGraph_edgeSet_vertical (G := G) v⟩ :
      (doubleCoverGraph G).edgeSet)
  have hout :
      ((eDouble : (doubleCoverGraph G).edgeSet) : Sym2 (V ⊕ V)).out = (Sum.inl v, Sum.inr v) ∨
        ((eDouble : (doubleCoverGraph G).edgeSet) : Sym2 (V ⊕ V)).out = (Sum.inr v, Sum.inl v) := by
    -- The mixed vertical edge again has only the two endpoint orders allowed by `Sym2.out`.
    simpa [eDouble] using
      sym2Out_eq_pair_or_swap (z := ((eDouble : (doubleCoverGraph G).edgeSet) : Sym2 (V ⊕ V)))
        (a := Sum.inl v) (b := Sum.inr v) rfl
  -- Both endpoint orders fall into the residual-slack branches of `doubleCoverLift`.
  rcases hout with hpair | hswap
  · simpa [eDouble] using
      doubleCoverLift_eq_of_out_eq_mixed_left (G := G) (x := x) (e := eDouble) (u := v) (v := v)
        hpair
  · simpa [eDouble] using
      doubleCoverLift_eq_of_out_eq_mixed_right (G := G) (x := x) (e := eDouble) (u := v) (v := v)
        hswap

/-- On a vertical doubled edge, the lift stores the residual slack of
the source incidence equation at that vertex. -/
private lemma doubleCoverLift_verticalEdge
    (x : G.edgeSet → ℝ) (v : V) :
    doubleCoverLift (G := G) x (doubleCoverVerticalEdge (G := G) v) =
      1 - sourceIncidenceSum (G := G) x v := by
  -- Rewrite the named vertical edge to the raw mixed edge handled by the dedicated adapter.
  rw [doubleCoverVerticalEdge_eq_mk (G := G) v]
  exact doubleCoverLift_verticalEdge_rawEval (G := G) x v

/-- On the incidence vector of a matching, the lifted vertical edge at
`v` records exactly whether `v` is unmatched. -/
private lemma doubleCoverLift_verticalEdge_matching_eq_indicator
    {M : G.Subgraph} (hM : M.IsMatching) (v : V) :
    doubleCoverLift (G := G) (M.edgeIncidenceVector ℝ)
        (doubleCoverVerticalEdge (G := G) v) =
      if v ∈ M.verts then 0 else 1 := by
  -- Rewrite the vertical coordinate as `1` minus the source incidence indicator of `M` at `v`.
  rw [doubleCoverLift_verticalEdge (G := G) (x := M.edgeIncidenceVector ℝ) v]
  rw [sourceIncidenceSum_matching_eq_indicator (G := G) hM v]
  by_cases hv : v ∈ M.verts
  · -- Covered vertices have residual slack `0`.
    simp [hv]
  · -- Uncovered vertices have residual slack `1`.
    simp [hv]

/-- The lower horizontal doubled edge is induced by `Utilde` exactly
when both lower-copy endpoints lie in `Utilde`. -/
private lemma mem_inducedEdgeFinset_doubleCoverLowerEdge_iff
    (Utilde : Set (V ⊕ V)) (e : G.edgeSet) :
    doubleCoverLowerEdge (G := G) e ∈ (doubleCoverGraph G).inducedEdgeCoordFinset Utilde ↔
      Sum.inl e.1.out.1 ∈ Utilde ∧ Sum.inl e.1.out.2 ∈ Utilde := by
  rw [mem_inducedEdgeFinset_endpoints_iff]
  rcases sym2Out_eq_pair_or_swap (doubleCoverLowerEdge (G := G) e).1
      (Sum.inl e.1.out.1) (Sum.inl e.1.out.2) rfl with hout | hout <;>
    simp only [hout, and_comm]

/-- The upper horizontal doubled edge is induced by `Utilde` exactly
when both upper-copy endpoints lie in `Utilde`. -/
private lemma mem_inducedEdgeFinset_doubleCoverUpperEdge_iff
    (Utilde : Set (V ⊕ V)) (e : G.edgeSet) :
    doubleCoverUpperEdge (G := G) e ∈ (doubleCoverGraph G).inducedEdgeCoordFinset Utilde ↔
      Sum.inr e.1.out.1 ∈ Utilde ∧ Sum.inr e.1.out.2 ∈ Utilde := by
  rw [mem_inducedEdgeFinset_endpoints_iff]
  rcases sym2Out_eq_pair_or_swap (doubleCoverUpperEdge (G := G) e).1
      (Sum.inr e.1.out.1) (Sum.inr e.1.out.2) rfl with hout | hout <;>
    simp only [hout, and_comm]

/-- The vertical doubled edge is induced by `Utilde` exactly when
`Utilde` contains both copies of `v`. -/
private lemma mem_inducedEdgeFinset_doubleCoverVerticalEdge_iff
    (Utilde : Set (V ⊕ V)) (v : V) :
    doubleCoverVerticalEdge (G := G) v ∈ (doubleCoverGraph G).inducedEdgeCoordFinset Utilde ↔
      Sum.inl v ∈ Utilde ∧ Sum.inr v ∈ Utilde := by
  rw [mem_inducedEdgeFinset_endpoints_iff]
  rcases sym2Out_eq_pair_or_swap (doubleCoverVerticalEdge (G := G) v).1
      (Sum.inl v) (Sum.inr v) rfl with hout | hout <;>
    simp only [hout, and_comm]

/-- The lower horizontal doubled edge lies in the cut of `Utilde`
exactly when the two lower-copy endpoints lie on opposite sides of `Utilde`. -/
private lemma mem_cutEdgeFinset_doubleCoverLowerEdge_iff
    (Utilde : Set (V ⊕ V)) (e : G.edgeSet) :
    doubleCoverLowerEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde ↔
      (Sum.inl e.1.out.1 ∈ Utilde) ≠ (Sum.inl e.1.out.2 ∈ Utilde) := by
  rw [SimpleGraph.mem_cutEdgeFinset_edge_iff (G := doubleCoverGraph G)]
  rcases sym2Out_eq_pair_or_swap (doubleCoverLowerEdge (G := G) e).1
      (Sum.inl e.1.out.1) (Sum.inl e.1.out.2) rfl with hout | hout <;>
    rw [hout] <;> by_cases h₁ : Sum.inl e.1.out.1 ∈ Utilde <;>
      by_cases h₂ : Sum.inl e.1.out.2 ∈ Utilde <;> simp [h₁, h₂]

/-- The upper horizontal doubled edge lies in the cut of `Utilde`
exactly when the two upper-copy endpoints lie on opposite sides of `Utilde`. -/
private lemma mem_cutEdgeFinset_doubleCoverUpperEdge_iff
    (Utilde : Set (V ⊕ V)) (e : G.edgeSet) :
    doubleCoverUpperEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde ↔
      (Sum.inr e.1.out.1 ∈ Utilde) ≠ (Sum.inr e.1.out.2 ∈ Utilde) := by
  rw [SimpleGraph.mem_cutEdgeFinset_edge_iff (G := doubleCoverGraph G)]
  rcases sym2Out_eq_pair_or_swap (doubleCoverUpperEdge (G := G) e).1
      (Sum.inr e.1.out.1) (Sum.inr e.1.out.2) rfl with hout | hout <;>
    rw [hout] <;> by_cases h₁ : Sum.inr e.1.out.1 ∈ Utilde <;>
      by_cases h₂ : Sum.inr e.1.out.2 ∈ Utilde <;> simp [h₁, h₂]

/-- The vertical doubled edge lies in the cut of `Utilde` exactly when
`Utilde` contains exactly one copy of `v`. -/
private lemma mem_cutEdgeFinset_doubleCoverVerticalEdge_iff
    (Utilde : Set (V ⊕ V)) (v : V) :
    doubleCoverVerticalEdge (G := G) v ∈ (doubleCoverGraph G).cutEdgeFinset Utilde ↔
      (Sum.inl v ∈ Utilde) ≠ (Sum.inr v ∈ Utilde) := by
  rw [SimpleGraph.mem_cutEdgeFinset_edge_iff (G := doubleCoverGraph G)]
  rcases sym2Out_eq_pair_or_swap (doubleCoverVerticalEdge (G := G) v).1
      (Sum.inl v) (Sum.inr v) rfl with hout | hout <;>
    rw [hout] <;> by_cases h₁ : Sum.inl v ∈ Utilde <;>
      by_cases h₂ : Sum.inr v ∈ Utilde <;> simp [h₁, h₂]

omit [Fintype V] in
/-- The lower-copy edge constructor on source edges is injective. -/
private lemma doubleCoverLowerEdge_injective :
    Function.Injective (doubleCoverLowerEdge (G := G)) := by
  intro e₁ e₂ h
  have hvals :
      Sym2.map (fun x : V ↦ (Sum.inl x : V ⊕ V)) (e₁ : Sym2 V) =
        Sym2.map (fun x : V ↦ (Sum.inl x : V ⊕ V)) (e₂ : Sym2 V) := by
    -- Push the equality down to `Sym2` and rewrite both sides through the map description.
    have hcoe :
        (((doubleCoverLowerEdge (G := G) e₁ : (doubleCoverGraph G).edgeSet) : Sym2 (V ⊕ V))) =
          (((doubleCoverLowerEdge (G := G) e₂ : (doubleCoverGraph G).edgeSet) :
            Sym2 (V ⊕ V))) := by
      exact congrArg (fun z : (doubleCoverGraph G).edgeSet ↦ (z : Sym2 (V ⊕ V))) h
    rw [coe_doubleCoverLowerEdge_eq_map, coe_doubleCoverLowerEdge_eq_map] at hcoe
    exact hcoe
  have hinl : Function.Injective (fun x : V ↦ (Sum.inl x : V ⊕ V)) := by
    intro a b hab
    exact Sum.inl.inj hab
  -- `Sym2.map` reflects equality because `Sum.inl` is injective.
  exact Subtype.ext ((Sym2.map.injective hinl) hvals)

omit [Fintype V] in
/-- The upper-copy edge constructor on source edges is injective. -/
private lemma doubleCoverUpperEdge_injective :
    Function.Injective (doubleCoverUpperEdge (G := G)) := by
  intro e₁ e₂ h
  have hvals :
      Sym2.map (fun x : V ↦ (Sum.inr x : V ⊕ V)) (e₁ : Sym2 V) =
        Sym2.map (fun x : V ↦ (Sum.inr x : V ⊕ V)) (e₂ : Sym2 V) := by
    -- Push the equality down to `Sym2` and rewrite both sides through the map description.
    have hcoe :
        (((doubleCoverUpperEdge (G := G) e₁ : (doubleCoverGraph G).edgeSet) : Sym2 (V ⊕ V))) =
          (((doubleCoverUpperEdge (G := G) e₂ : (doubleCoverGraph G).edgeSet) :
            Sym2 (V ⊕ V))) := by
      exact congrArg (fun z : (doubleCoverGraph G).edgeSet ↦ (z : Sym2 (V ⊕ V))) h
    rw [coe_doubleCoverUpperEdge_eq_map, coe_doubleCoverUpperEdge_eq_map] at hcoe
    exact hcoe
  have hinr : Function.Injective (fun x : V ↦ (Sum.inr x : V ⊕ V)) := by
    intro a b hab
    exact Sum.inr.inj hab
  -- `Sym2.map` reflects equality because `Sum.inr` is injective.
  exact Subtype.ext ((Sym2.map.injective hinr) hvals)

omit [Fintype V] in
/-- The vertical edge constructor on source vertices is injective. -/
private lemma doubleCoverVerticalEdge_injective :
    Function.Injective (doubleCoverVerticalEdge (G := G)) := by
  intro v w h
  have hvals : s(Sum.inl v, Sum.inr v) = s(Sum.inl w, Sum.inr w) := by
    -- The named vertical edges are definitionally the mixed doubled edges.
    simpa [doubleCoverVerticalEdge] using
      congrArg (fun z : (doubleCoverGraph G).edgeSet ↦ (z : Sym2 (V ⊕ V))) h
  rw [Sym2.eq_iff] at hvals
  rcases hvals with ⟨hleft, _⟩ | ⟨hswap, _⟩
  · exact Sum.inl.inj hleft
  · cases hswap

/-- A lower horizontal doubled edge is incident to `Sum.inl v` exactly
when the source edge is incident to `v`. -/
private lemma mem_incidenceFinset_doubleCoverLowerEdge_left_iff
    (v : V) (e : G.edgeSet) :
    (doubleCoverLowerEdge (G := G) e : Sym2 (V ⊕ V)) ∈
        (doubleCoverGraph G).incidenceFinset (Sum.inl v) ↔
      (e : Sym2 V) ∈ G.incidenceFinset v := by
  rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.edge_mem_incidenceSet_iff]
  rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.edge_mem_incidenceSet_iff]
  rw [coe_doubleCoverLowerEdge_eq_map]
  constructor
  · intro h
    rcases (Sym2.mem_map).1 h with ⟨w, hw, hwv⟩
    have hwv' : w = v := Sum.inl.inj hwv
    simpa [hwv'] using hw
  · intro h
    exact (Sym2.mem_map).2 ⟨v, h, rfl⟩

/-- An upper horizontal doubled edge is never incident to `Sum.inl v`.
-/
private lemma mem_incidenceFinset_doubleCoverUpperEdge_left_iff
    (v : V) (e : G.edgeSet) :
    (doubleCoverUpperEdge (G := G) e : Sym2 (V ⊕ V)) ∈
        (doubleCoverGraph G).incidenceFinset (Sum.inl v) ↔ False := by
  rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.edge_mem_incidenceSet_iff]
  rw [coe_doubleCoverUpperEdge_eq_map]
  constructor
  · intro h
    rcases (Sym2.mem_map).1 h with ⟨w, -, hw⟩
    cases hw
  · intro h
    cases h

/-- The vertical doubled edge above `w` is incident to `Sum.inl v`
exactly when `w = v`. -/
private lemma mem_incidenceFinset_doubleCoverVerticalEdge_left_iff
    (v w : V) :
    (doubleCoverVerticalEdge (G := G) w : Sym2 (V ⊕ V)) ∈
        (doubleCoverGraph G).incidenceFinset (Sum.inl v) ↔
      w = v := by
  rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.edge_mem_incidenceSet_iff]
  change Sum.inl v ∈ s(Sum.inl w, Sum.inr w) ↔ w = v
  rw [Sym2.mem_iff]
  constructor
  · intro h
    rcases h with h | h
    · exact (Sum.inl.inj h).symm
    · cases h
  · intro h
    subst h
    simp

/-- A lower horizontal doubled edge is never incident to `Sum.inr v`.
-/
private lemma mem_incidenceFinset_doubleCoverLowerEdge_right_iff
    (v : V) (e : G.edgeSet) :
    (doubleCoverLowerEdge (G := G) e : Sym2 (V ⊕ V)) ∈
        (doubleCoverGraph G).incidenceFinset (Sum.inr v) ↔ False := by
  rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.edge_mem_incidenceSet_iff]
  rw [coe_doubleCoverLowerEdge_eq_map]
  constructor
  · intro h
    rcases (Sym2.mem_map).1 h with ⟨w, -, hw⟩
    cases hw
  · intro h
    cases h

/-- An upper horizontal doubled edge is incident to `Sum.inr v` exactly
when the source edge is incident to `v`. -/
private lemma mem_incidenceFinset_doubleCoverUpperEdge_right_iff
    (v : V) (e : G.edgeSet) :
    (doubleCoverUpperEdge (G := G) e : Sym2 (V ⊕ V)) ∈
        (doubleCoverGraph G).incidenceFinset (Sum.inr v) ↔
      (e : Sym2 V) ∈ G.incidenceFinset v := by
  rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.edge_mem_incidenceSet_iff]
  rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.edge_mem_incidenceSet_iff]
  rw [coe_doubleCoverUpperEdge_eq_map]
  constructor
  · intro h
    rcases (Sym2.mem_map).1 h with ⟨w, hw, hwv⟩
    have hwv' : w = v := Sum.inr.inj hwv
    simpa [hwv'] using hw
  · intro h
    exact (Sym2.mem_map).2 ⟨v, h, rfl⟩

/-- The vertical doubled edge above `w` is incident to `Sum.inr v`
exactly when `w = v`. -/
private lemma mem_incidenceFinset_doubleCoverVerticalEdge_right_iff
    (v w : V) :
    (doubleCoverVerticalEdge (G := G) w : Sym2 (V ⊕ V)) ∈
        (doubleCoverGraph G).incidenceFinset (Sum.inr v) ↔
      w = v := by
  rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.edge_mem_incidenceSet_iff]
  change Sum.inr v ∈ s(Sum.inl w, Sum.inr w) ↔ w = v
  rw [Sym2.mem_iff]
  constructor
  · intro h
    rcases h with h | h
    · cases h
    · exact (Sum.inr.inj h).symm
  · intro h
    subst h
    simp

/-- The edges incident to `Sum.inl v` are exactly the lower horizontal
copies of the source edges incident to `v`, together with the vertical edge at `v`. -/
private lemma incidenceFinset_lower_eq_insert_image (v : V) :
    (Finset.univ.filter
      (fun e : (doubleCoverGraph G).edgeSet ↦
        (e : Sym2 (V ⊕ V)) ∈ (doubleCoverGraph G).incidenceFinset (Sum.inl v))) =
      insert (doubleCoverVerticalEdge (G := G) v)
        ((Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).image
          (doubleCoverLowerEdge (G := G))) := by
  -- Compare both finsets pointwise using the doubled-edge classification.
  ext e
  constructor
  · intro he
    have heInc :
        (e : Sym2 (V ⊕ V)) ∈ (doubleCoverGraph G).incidenceFinset (Sum.inl v) :=
      (Finset.mem_filter.mp he).2
    rw [Finset.mem_insert, Finset.mem_image]
    rcases doubleCoverEdge_cases
        (G := G) e with
      (⟨e₀, rfl⟩ | ⟨e₀, rfl⟩ | ⟨w, rfl⟩)
    · right
      refine ⟨e₀, ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact (mem_incidenceFinset_doubleCoverLowerEdge_left_iff (G := G) v e₀).1 heInc
    · exact False.elim
        ((mem_incidenceFinset_doubleCoverUpperEdge_left_iff (G := G) v e₀).1 heInc)
    · left
      have hw : w = v :=
        (mem_incidenceFinset_doubleCoverVerticalEdge_left_iff (G := G) v w).1 heInc
      subst hw
      rfl
  · intro he
    rw [Finset.mem_insert] at he
    rcases he with rfl | he
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact (mem_incidenceFinset_doubleCoverVerticalEdge_left_iff (G := G) v v).2 rfl
    · rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
      have he₀Inc : (e₀ : Sym2 V) ∈ G.incidenceFinset v := (Finset.mem_filter.mp he₀).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.edge_mem_incidenceSet_iff]
      rw [coe_doubleCoverLowerEdge_eq_map]
      rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.edge_mem_incidenceSet_iff] at he₀Inc
      exact (Sym2.mem_map).2 ⟨v, he₀Inc, rfl⟩

/-- The edges incident to `Sum.inr v` are exactly the upper horizontal
copies of the source edges incident to `v`, together with the vertical edge at `v`. -/
private lemma incidenceFinset_upper_eq_insert_image (v : V) :
    (Finset.univ.filter
      (fun e : (doubleCoverGraph G).edgeSet ↦
        (e : Sym2 (V ⊕ V)) ∈ (doubleCoverGraph G).incidenceFinset (Sum.inr v))) =
      insert (doubleCoverVerticalEdge (G := G) v)
        ((Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).image
          (doubleCoverUpperEdge (G := G))) := by
  -- Compare both finsets pointwise using the doubled-edge classification.
  ext e
  constructor
  · intro he
    have heInc :
        (e : Sym2 (V ⊕ V)) ∈ (doubleCoverGraph G).incidenceFinset (Sum.inr v) :=
      (Finset.mem_filter.mp he).2
    rw [Finset.mem_insert, Finset.mem_image]
    rcases doubleCoverEdge_cases
        (G := G) e with
      (⟨e₀, rfl⟩ | ⟨e₀, rfl⟩ | ⟨w, rfl⟩)
    · exact False.elim
        ((mem_incidenceFinset_doubleCoverLowerEdge_right_iff (G := G) v e₀).1 heInc)
    · right
      refine ⟨e₀, ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact (mem_incidenceFinset_doubleCoverUpperEdge_right_iff (G := G) v e₀).1 heInc
    · left
      have hw : w = v :=
        (mem_incidenceFinset_doubleCoverVerticalEdge_right_iff (G := G) v w).1 heInc
      subst hw
      rfl
  · intro he
    rw [Finset.mem_insert] at he
    rcases he with rfl | he
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact (mem_incidenceFinset_doubleCoverVerticalEdge_right_iff (G := G) v v).2 rfl
    · rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
      have he₀Inc : (e₀ : Sym2 V) ∈ G.incidenceFinset v := (Finset.mem_filter.mp he₀).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.edge_mem_incidenceSet_iff]
      rw [coe_doubleCoverUpperEdge_eq_map]
      rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.edge_mem_incidenceSet_iff] at he₀Inc
      exact (Sym2.mem_map).2 ⟨v, he₀Inc, rfl⟩

/-- The vertical edge at `v` is not one of the lower horizontal copies
appearing in the lower-incidence decomposition. -/
private lemma doubleCoverVerticalEdge_not_mem_lowerImage (v : V) :
    doubleCoverVerticalEdge (G := G) v ∉
      (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).image
        (doubleCoverLowerEdge (G := G)) := by
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨e, -, heq⟩
  have hval :
      ((doubleCoverLowerEdge (G := G) e : (doubleCoverGraph G).edgeSet) : Sym2 (V ⊕ V)) =
        s(Sum.inl v, Sum.inr v) := by
    -- Translate the image equality to the underlying unordered pairs.
    simpa [doubleCoverVerticalEdge] using
      congrArg (fun z : (doubleCoverGraph G).edgeSet ↦ (z : Sym2 (V ⊕ V))) heq
  have hmemRight : Sum.inr v ∈ Sym2.map Sum.inl (e : Sym2 V) := by
    -- The vertical edge contains `Sum.inr v`, so the equal lower edge would as well.
    rw [← coe_doubleCoverLowerEdge_eq_map (G := G) e, hval]
    simp [Sym2.mem_iff]
  rcases (Sym2.mem_map).1 hmemRight with ⟨w, -, hw⟩
  cases hw

/-- The vertical edge at `v` is not one of the upper horizontal copies
appearing in the upper-incidence decomposition. -/
private lemma doubleCoverVerticalEdge_not_mem_upperImage (v : V) :
    doubleCoverVerticalEdge (G := G) v ∉
      (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).image
        (doubleCoverUpperEdge (G := G)) := by
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨e, -, heq⟩
  have hval :
      ((doubleCoverUpperEdge (G := G) e : (doubleCoverGraph G).edgeSet) : Sym2 (V ⊕ V)) =
        s(Sum.inl v, Sum.inr v) := by
    -- Translate the image equality to the underlying unordered pairs.
    simpa [doubleCoverVerticalEdge] using
      congrArg (fun z : (doubleCoverGraph G).edgeSet ↦ (z : Sym2 (V ⊕ V))) heq
  have hmemLeft : Sum.inl v ∈ Sym2.map Sum.inr (e : Sym2 V) := by
    -- The vertical edge contains `Sum.inl v`, so the equal upper edge would as well.
    rw [← coe_doubleCoverUpperEdge_eq_map (G := G) e, hval]
    simp [Sym2.mem_iff]
  rcases (Sym2.mem_map).1 hmemLeft with ⟨w, -, hw⟩
  cases hw

/-- Every doubled vertex sees total incident weight `1` under the named
double-cover lift. -/
private lemma doubleCoverLift_incidenceSum_eq_one
    {x : G.edgeSet → ℝ} (hx : x ∈ matchingConstraintSet G) :
    ∀ w : V ⊕ V,
      (Finset.univ.filter
        fun e : (doubleCoverGraph G).edgeSet ↦
          (e : Sym2 (V ⊕ V)) ∈ (doubleCoverGraph G).incidenceFinset w).sum
            (doubleCoverLift (G := G) x) = 1 := by
  intro w
  cases w with
  | inl v =>
      rw [incidenceFinset_lower_eq_insert_image (G := G) v]
      rw [Finset.sum_insert (doubleCoverVerticalEdge_not_mem_lowerImage (G := G) v)]
      have hImageSum :
          (((Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).image
              (doubleCoverLowerEdge (G := G))).sum (doubleCoverLift (G := G) x)) =
            sourceIncidenceSum (G := G) x v := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl ?_
          intro e he
          exact doubleCoverLift_lowerEdge (G := G) x e
        · intro e he e' he' hEq
          exact doubleCoverLowerEdge_injective (G := G) hEq
      -- The lower horizontal weights contribute the source incidence sum, and the vertical edge
      -- contributes the residual slack.
      calc
        doubleCoverLift (G := G) x (doubleCoverVerticalEdge (G := G) v) +
            ((Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).image
              (doubleCoverLowerEdge (G := G))).sum (doubleCoverLift (G := G) x) =
          (1 - sourceIncidenceSum (G := G) x v) + sourceIncidenceSum (G := G) x v := by
            rw [doubleCoverLift_verticalEdge, hImageSum]
        _ = 1 := by ring
  | inr v =>
      rw [incidenceFinset_upper_eq_insert_image (G := G) v]
      rw [Finset.sum_insert (doubleCoverVerticalEdge_not_mem_upperImage (G := G) v)]
      have hImageSum :
          (((Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).image
              (doubleCoverUpperEdge (G := G))).sum (doubleCoverLift (G := G) x)) =
            sourceIncidenceSum (G := G) x v := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl ?_
          intro e he
          exact doubleCoverLift_upperEdge (G := G) x e
        · intro e he e' he' hEq
          exact doubleCoverUpperEdge_injective (G := G) hEq
      -- The upper horizontal weights contribute the source incidence sum, and the vertical edge
      -- contributes the residual slack.
      calc
        doubleCoverLift (G := G) x (doubleCoverVerticalEdge (G := G) v) +
            ((Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).image
              (doubleCoverUpperEdge (G := G))).sum (doubleCoverLift (G := G) x) =
          (1 - sourceIncidenceSum (G := G) x v) + sourceIncidenceSum (G := G) x v := by
            rw [doubleCoverLift_verticalEdge, hImageSum]
        _ = 1 := by ring

/-- The doubled lift is coordinatewise nonnegative because horizontal
coordinates reuse `x`, while each vertical coordinate is the residual slack in a degree
inequality of `matchingConstraintSet G`. -/
private lemma doubleCoverLift_nonneg
    {x : G.edgeSet → ℝ} (hx : x ∈ matchingConstraintSet G) :
    ∀ e : (doubleCoverGraph G).edgeSet, 0 ≤ doubleCoverLift (G := G) x e := by
  rcases (SimpleGraph.mem_matchingConstraintSet_iff (G := G) (x := x)).1 hx with
    ⟨hx_nonneg, -, -⟩
  intro e
  rcases doubleCoverEdge_cases
      (G := G) e with
    (⟨e₀, rfl⟩ | ⟨e₀, rfl⟩ | ⟨v, rfl⟩)
  · -- Lower horizontal coordinates are copied directly from the source vector.
    rw [doubleCoverLift_lowerEdge]
    exact hx_nonneg e₀
  · -- Upper horizontal coordinates are copied directly from the source vector.
    rw [doubleCoverLift_upperEdge]
    exact hx_nonneg e₀
  · -- Vertical coordinates are residual slacks in the source degree inequalities.
    rw [doubleCoverLift_verticalEdge]
    have hdeg := incidentSum_le_one_of_mem_matchingConstraintSet (G := G) hx v
    simpa [sourceIncidenceSum] using sub_nonneg.mpr hdeg

/-- Summing the vertical coordinates of the doubled lift over a source
vertex set produces the `|T| - 2 x(E[T]) - x(δ(T))` expression. -/
private lemma doubleCoverLift_verticalSum_eq
    (x : G.edgeSet → ℝ) (T : Set V) :
    Finset.sum T.toFinite.toFinset
      (fun v ↦ doubleCoverLift (G := G) x (doubleCoverVerticalEdge (G := G) v)) =
        (T.ncard : ℝ) - 2 * (G.inducedEdgeCoordFinset T).sum x - (G.cutEdgeFinset T).sum x := by
  -- Rewrite each vertical coordinate to the residual slack `1 - sourceIncidenceSum`.
  calc
    Finset.sum T.toFinite.toFinset
        (fun v ↦ doubleCoverLift (G := G) x (doubleCoverVerticalEdge (G := G) v)) =
      Finset.sum T.toFinite.toFinset (fun v ↦ (1 : ℝ) - sourceIncidenceSum (G := G) x v) := by
        refine Finset.sum_congr rfl ?_
        intro v hv
        rw [doubleCoverLift_verticalEdge]
    _ = (T.ncard : ℝ) -
          Finset.sum T.toFinite.toFinset (fun v ↦ sourceIncidenceSum (G := G) x v) := by
        rw [Finset.sum_sub_distrib]
        simp [Set.ncard_eq_toFinset_card']
    _ = (T.ncard : ℝ) - (2 * (G.inducedEdgeCoordFinset T).sum x + (G.cutEdgeFinset T).sum x) := by
        congr 1
        simpa [sourceIncidenceSum, Set.toFinite_toFinset] using
          sum_incidence_eq_two_mul_induced_add_cut (G := G) T x
    _ = (T.ncard : ℝ) - 2 * (G.inducedEdgeCoordFinset T).sum x - (G.cutEdgeFinset T).sum x := by
        ring

/-- The vertices of an odd doubled set split into the source vertices
with exactly one copy in the set, together with paired source vertices whose two copies both lie
in the set. -/
private lemma doubleCoverSplitCard_eq
    (Utilde : Set (V ⊕ V)) :
    Utilde.ncard =
      ({v : V | (Sum.inl v ∈ Utilde) ≠ (Sum.inr v ∈ Utilde)}).ncard +
        2 * ({v : V | Sum.inl v ∈ Utilde ∧ Sum.inr v ∈ Utilde}).ncard := by
  let F : Finset (V ⊕ V) := Utilde.toFinite.toFinset
  let L : Finset V := Finset.univ.filter fun v : V ↦ Sum.inl v ∈ Utilde
  let R : Finset V := Finset.univ.filter fun v : V ↦ Sum.inr v ∈ Utilde
  let U : Finset V := Finset.univ.filter
    fun v : V ↦ (Sum.inl v ∈ Utilde) ≠ (Sum.inr v ∈ Utilde)
  let T : Finset V := Finset.univ.filter
    fun v : V ↦ Sum.inl v ∈ Utilde ∧ Sum.inr v ∈ Utilde
  let isLower : V ⊕ V → Prop := fun w ↦ ∃ v : V, w = Sum.inl v
  let inlEmb : V ↪ V ⊕ V := ⟨Sum.inl, by
    intro a b h
    exact Sum.inl.inj h⟩
  let inrEmb : V ↪ V ⊕ V := ⟨Sum.inr, by
    intro a b h
    exact Sum.inr.inj h⟩
  have hleftFilter :
      Finset.filter isLower F = Finset.map inlEmb L := by
    -- The lower-copy points of `Utilde` are exactly the `Sum.inl` image of the left source set.
    ext w
    cases w with
    | inl v =>
        constructor
        · intro hw
          refine Finset.mem_map.2 ⟨v, ?_, rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simpa [F] using (Finset.mem_filter.mp hw).1
        · intro hmap
          rcases Finset.mem_map.mp hmap with ⟨a, ha, haEq⟩
          have ha' : a = v := Sum.inl.inj haEq
          subst ha'
          refine Finset.mem_filter.mpr ⟨?_, by simp [isLower]⟩
          simpa [F] using (Finset.mem_filter.mp ha).2
    | inr v =>
        constructor
        · intro hw
          rcases (Finset.mem_filter.mp hw).2 with ⟨a, ha⟩
          cases ha
        · intro hmap
          rcases Finset.mem_map.mp hmap with ⟨a, -, haEq⟩
          cases haEq
  have hrightFilter :
      Finset.filter (fun w : V ⊕ V ↦ ¬ isLower w) F = Finset.map inrEmb R := by
    -- The complement of the lower-copy points is the upper-copy image.
    ext w
    cases w with
    | inl v =>
        constructor
        · intro hw
          exact False.elim ((Finset.mem_filter.mp hw).2 ⟨v, rfl⟩)
        · intro hmap
          rcases Finset.mem_map.mp hmap with ⟨a, -, haEq⟩
          cases haEq
    | inr v =>
        constructor
        · intro hw
          refine Finset.mem_map.2 ⟨v, ?_, rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simpa [F] using (Finset.mem_filter.mp hw).1
        · intro hmap
          rcases Finset.mem_map.mp hmap with ⟨a, ha, haEq⟩
          have ha' : a = v := Sum.inr.inj haEq
          subst ha'
          exact Finset.mem_filter.mpr
            ⟨by simpa [F] using (Finset.mem_filter.mp ha).2, by simp [isLower]⟩
  have hpartition :
      Finset.filter isLower F ∪ Finset.filter (fun w : V ⊕ V ↦ ¬ isLower w) F = F := by
    -- Every vertex of the doubled graph is either a lower copy or an upper copy.
    ext w
    by_cases hw : isLower w
    · simp [hw]
    · simp [hw]
  have hcardLR : F.card = L.card + R.card := by
    have hdisj :
        Disjoint (Finset.filter isLower F)
          (Finset.filter (fun w : V ⊕ V ↦ ¬ isLower w) F) := by
      exact Finset.disjoint_filter_filter_not F F isLower
    calc
      F.card = (Finset.filter isLower F ∪ Finset.filter (fun w : V ⊕ V ↦ ¬ isLower w) F).card := by
        rw [hpartition]
      _ = (Finset.filter isLower F).card +
            (Finset.filter (fun w : V ⊕ V ↦ ¬ isLower w) F).card := by
        rw [Finset.card_union]
        rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj]
        simp
      _ = (Finset.map inlEmb L).card + (Finset.map inrEmb R).card := by
        rw [hleftFilter, hrightFilter]
      _ = L.card + R.card := by
        simp
  have hcardUT : L.card + R.card = U.card + 2 * T.card := by
    -- Count each source vertex by the number of its two copies lying in `Utilde`.
    calc
      L.card + R.card =
          (∑ v ∈ Finset.univ, if Sum.inl v ∈ Utilde then 1 else 0) +
            ∑ v ∈ Finset.univ, if Sum.inr v ∈ Utilde then 1 else 0 := by
              dsimp [L, R]
              rw [Finset.card_filter, Finset.card_filter]
      _ =
          ∑ v ∈ Finset.univ,
            ((if Sum.inl v ∈ Utilde then 1 else 0) +
              (if Sum.inr v ∈ Utilde then 1 else 0)) := by
              rw [← Finset.sum_add_distrib]
      _ =
          ∑ v ∈ Finset.univ,
            ((if (Sum.inl v ∈ Utilde) ≠ (Sum.inr v ∈ Utilde) then 1 else 0) +
              2 * (if Sum.inl v ∈ Utilde ∧ Sum.inr v ∈ Utilde then 1 else 0)) := by
              refine Finset.sum_congr rfl ?_
              intro v hv
              by_cases hL : Sum.inl v ∈ Utilde <;> by_cases hR : Sum.inr v ∈ Utilde <;>
                norm_num [hL, hR]
      _ =
          (∑ v ∈ Finset.univ,
            if (Sum.inl v ∈ Utilde) ≠ (Sum.inr v ∈ Utilde) then 1 else 0) +
            ∑ v ∈ Finset.univ,
              2 * (if Sum.inl v ∈ Utilde ∧ Sum.inr v ∈ Utilde then 1 else 0) := by
              rw [Finset.sum_add_distrib]
      _ =
          (∑ v ∈ Finset.univ,
            if (Sum.inl v ∈ Utilde) ≠ (Sum.inr v ∈ Utilde) then 1 else 0) +
            2 * (∑ v ∈ Finset.univ,
              if Sum.inl v ∈ Utilde ∧ Sum.inr v ∈ Utilde then 1 else 0) := by
              rw [← Finset.mul_sum]
      _ = U.card + 2 * T.card := by
        rw [show U.card =
            ∑ v ∈ Finset.univ, if (Sum.inl v ∈ Utilde) ≠ (Sum.inr v ∈ Utilde) then 1 else 0 by
              dsimp [U]
              rw [Finset.card_filter]]
        rw [show T.card =
            ∑ v ∈ Finset.univ, if Sum.inl v ∈ Utilde ∧ Sum.inr v ∈ Utilde then 1 else 0 by
              dsimp [T]
              rw [Finset.card_filter]]
  have hUcard :
      ({v : V | (Sum.inl v ∈ Utilde) ≠ (Sum.inr v ∈ Utilde)}).ncard = U.card := by
    rw [Set.ncard_eq_toFinset_card']
    apply congrArg Finset.card
    ext v
    simp [U]
  have hTcard :
      ({v : V | Sum.inl v ∈ Utilde ∧ Sum.inr v ∈ Utilde}).ncard = T.card := by
    rw [Set.ncard_eq_toFinset_card']
    apply congrArg Finset.card
    ext v
    simp [T]
  -- Combine the doubled-vertex partition with the pointwise source-vertex count identity.
  calc
    Utilde.ncard = F.card := by
      simp [F, Set.ncard_eq_toFinset_card']
    _ = L.card + R.card := hcardLR
    _ = U.card + 2 * T.card := hcardUT
    _ = ({v : V | (Sum.inl v ∈ Utilde) ≠ (Sum.inr v ∈ Utilde)}).ncard +
          2 * ({v : V | Sum.inl v ∈ Utilde ∧ Sum.inr v ∈ Utilde}).ncard := by
      rw [← hUcard, ← hTcard]

/-- If a doubled vertex set has odd cardinality, then the source
vertices with exactly one copy in that set also have odd cardinality. -/
private lemma odd_sourceSplitSet_of_doubleCoverOdd
    (Utilde : Set (V ⊕ V)) (hOdd : Odd Utilde.ncard) :
    Odd ({v : V | (Sum.inl v ∈ Utilde) ≠ (Sum.inr v ∈ Utilde)}).ncard := by
  rcases hOdd with ⟨k, hk⟩
  refine ⟨k - ({v : V | Sum.inl v ∈ Utilde ∧ Sum.inr v ∈ Utilde}).ncard, ?_⟩
  -- The paired source vertices contribute an even term, so the split set inherits odd parity.
  have hsplit :
      ({v : V | (Sum.inl v ∈ Utilde) ≠ (Sum.inr v ∈ Utilde)}).ncard +
          2 * ({v : V | Sum.inl v ∈ Utilde ∧ Sum.inr v ∈ Utilde}).ncard =
        2 * k + 1 := by
    calc
      ({v : V | (Sum.inl v ∈ Utilde) ≠ (Sum.inr v ∈ Utilde)}).ncard +
          2 * ({v : V | Sum.inl v ∈ Utilde ∧ Sum.inr v ∈ Utilde}).ncard =
        Utilde.ncard := by
          rw [doubleCoverSplitCard_eq (Utilde := Utilde)]
      _ = 2 * k + 1 := hk
  omega

/-- A source cut edge for the split set contributes to at least one
horizontal doubled cut edge. -/
private lemma horizontalCutWitness_of_sourceSplitCut
    (Utilde : Set (V ⊕ V)) (e : G.edgeSet) :
    let U : Set V := {v : V | (Sum.inl v ∈ Utilde) ≠ (Sum.inr v ∈ Utilde)}
    e ∈ G.cutEdgeFinset U →
      doubleCoverLowerEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde ∨
        doubleCoverUpperEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde := by
  intro U hcut
  -- Rewrite the source cut and both doubled cuts to pure endpoint-membership propositions.
  rw [SimpleGraph.mem_cutEdgeFinset_edge_iff (G := G) (S := U) (e := e)] at hcut
  rw [mem_cutEdgeFinset_doubleCoverLowerEdge_iff (G := G) Utilde e]
  rw [mem_cutEdgeFinset_doubleCoverUpperEdge_iff (G := G) Utilde e]
  dsimp [U] at hcut ⊢
  by_cases h₁l : Sum.inl e.1.out.1 ∈ Utilde <;>
    by_cases h₁r : Sum.inr e.1.out.1 ∈ Utilde <;>
    by_cases h₂l : Sum.inl e.1.out.2 ∈ Utilde <;>
    by_cases h₂r : Sum.inr e.1.out.2 ∈ Utilde <;>
    simp [h₁l, h₁r, h₂l, h₂r] at hcut ⊢

/-- The two horizontal doubled cut indicators dominate the source cut
indicator for the split-vertex set `U := {v | (Sum.inl v ∈ Utilde) ≠ (Sum.inr v ∈ Utilde)}`. -/
private lemma doubleCoverHorizontalCutWeight_ge_sourceCutWeight
    (Utilde : Set (V ⊕ V)) {x : G.edgeSet → ℝ}
    (hx_nonneg : ∀ e : G.edgeSet, 0 ≤ x e) (e : G.edgeSet) :
    let U : Set V := {v : V | (Sum.inl v ∈ Utilde) ≠ (Sum.inr v ∈ Utilde)}
    (if doubleCoverLowerEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde then x e else 0) +
        (if doubleCoverUpperEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde then x e else 0) ≥
      if e ∈ G.cutEdgeFinset U then x e else 0 := by
  let U : Set V := {v : V | (Sum.inl v ∈ Utilde) ≠ (Sum.inr v ∈ Utilde)}
  change
    (if e ∈ G.cutEdgeFinset U then x e else 0) ≤
      (if doubleCoverLowerEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde then x e else 0) +
        (if doubleCoverUpperEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde then x e else 0)
  -- A source cut edge crosses at least one horizontal layer.
  by_cases hcut : e ∈ G.cutEdgeFinset U
  ·
    have hWitness :
        e ∈ G.cutEdgeFinset U →
          doubleCoverLowerEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde ∨
            doubleCoverUpperEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde := by
      simpa [U] using
        (horizontalCutWitness_of_sourceSplitCut (G := G) (Utilde := Utilde) (e := e))
    rcases hWitness hcut with
      hlower | hupper
    · by_cases hupperCut : doubleCoverUpperEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde
      · have hxsum : x e ≤ x e + x e := by
          linarith [hx_nonneg e]
        simpa [hcut, hlower, hupperCut, add_comm, add_left_comm, add_assoc] using hxsum
      · simp [hcut, hlower, hupperCut]
    · by_cases hlowerCut : doubleCoverLowerEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde
      · have hxsum : x e ≤ x e + x e := by
          linarith [hx_nonneg e]
        simpa [hcut, hlowerCut, hupper, add_comm, add_left_comm, add_assoc] using hxsum
      · simp [hcut, hlowerCut, hupper]
  · have hcut' :
        e ∉ G.cutEdgeFinset {v : V | ¬(Sum.inl v ∈ Utilde ↔ Sum.inr v ∈ Utilde)} := by
      simpa [U] using hcut
    by_cases hlowerCut : doubleCoverLowerEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde
    · by_cases hupperCut : doubleCoverUpperEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde
      · have hxsum : 0 ≤ x e + x e := by
          linarith [hx_nonneg e]
        simpa [hcut, hcut', hlowerCut, hupperCut, add_comm, add_left_comm, add_assoc] using hxsum
      · simpa [hcut, hcut', hlowerCut, hupperCut] using hx_nonneg e
    · by_cases hupperCut : doubleCoverUpperEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde
      · simpa [hcut, hcut', hlowerCut, hupperCut] using hx_nonneg e
      · simp [hcut, hlowerCut, hupperCut]

/-- The doubled cut across `Utilde` dominates the source cut across the
split-set `U := {v | (Sum.inl v ∈ Utilde) ≠ (Sum.inr v ∈ Utilde)}` together with the vertical
cut edges above `U`. -/
private lemma doubleCoverCutWeight_ge_sourceCutAddSplitVertical
    (Utilde : Set (V ⊕ V)) {x : G.edgeSet → ℝ}
    (hx_nonneg : ∀ e : G.edgeSet, 0 ≤ x e) :
    let U : Set V := {v : V | (Sum.inl v ∈ Utilde) ≠ (Sum.inr v ∈ Utilde)}
    ((doubleCoverGraph G).cutEdgeFinset Utilde).sum (doubleCoverLift (G := G) x) ≥
      (G.cutEdgeFinset U).sum x +
        Finset.sum U.toFinite.toFinset
          (fun v ↦ doubleCoverLift (G := G) x (doubleCoverVerticalEdge (G := G) v)) := by
  let U : Set V := {v : V | (Sum.inl v ∈ Utilde) ≠ (Sum.inr v ∈ Utilde)}
  change
    ((doubleCoverGraph G).cutEdgeFinset Utilde).sum (doubleCoverLift (G := G) x) ≥
      (G.cutEdgeFinset U).sum x +
        Finset.sum U.toFinite.toFinset
          (fun v ↦ doubleCoverLift (G := G) x (doubleCoverVerticalEdge (G := G) v))
  let lowerCutEdges : Finset (doubleCoverGraph G).edgeSet :=
    (Finset.univ.filter fun e : G.edgeSet ↦
      doubleCoverLowerEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde).image
        (doubleCoverLowerEdge (G := G))
  let upperCutEdges : Finset (doubleCoverGraph G).edgeSet :=
    (Finset.univ.filter fun e : G.edgeSet ↦
      doubleCoverUpperEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde).image
        (doubleCoverUpperEdge (G := G))
  let verticalCutEdges : Finset (doubleCoverGraph G).edgeSet :=
    (Finset.univ.filter fun v : V ↦
      doubleCoverVerticalEdge (G := G) v ∈ (doubleCoverGraph G).cutEdgeFinset Utilde).image
        (doubleCoverVerticalEdge (G := G))
  have hLowerUpperDisj : Disjoint lowerCutEdges upperCutEdges := by
    -- Lower and upper horizontal copies live on different sides of the doubled graph.
    rw [Finset.disjoint_left]
    intro de hdeLower hdeUpper
    rcases Finset.mem_image.mp hdeLower with ⟨eLower, -, hdeLowerEq⟩
    rcases Finset.mem_image.mp hdeUpper with ⟨eUpper, -, hdeUpperEq⟩
    have hEq :
        doubleCoverLowerEdge (G := G) eLower = doubleCoverUpperEdge (G := G) eUpper :=
      hdeLowerEq.trans hdeUpperEq.symm
    have hmem :
        Sum.inl eLower.1.out.1 ∈
          Sym2.map (fun v : V ↦ (Sum.inr v : V ⊕ V)) (eUpper : Sym2 V) := by
      rw [← coe_doubleCoverUpperEdge_eq_map (G := G) eUpper]
      rw [← hEq]
      rw [coe_doubleCoverLowerEdge_eq_map (G := G) eLower]
      exact (Sym2.mem_map).2 ⟨eLower.1.out.1, Sym2.out_fst_mem _, rfl⟩
    rcases (Sym2.mem_map).1 hmem with ⟨w, -, hw⟩
    cases hw
  have hLowerVerticalDisj : Disjoint lowerCutEdges verticalCutEdges := by
    -- A lower horizontal edge cannot be a mixed vertical edge.
    rw [Finset.disjoint_left]
    intro de hdeLower hdeVertical
    rcases Finset.mem_image.mp hdeLower with ⟨eLower, -, hdeLowerEq⟩
    rcases Finset.mem_image.mp hdeVertical with ⟨v, -, hdeVerticalEq⟩
    have hEq :
        doubleCoverLowerEdge (G := G) eLower = doubleCoverVerticalEdge (G := G) v :=
      hdeLowerEq.trans hdeVerticalEq.symm
    have hmem :
        Sum.inr v ∈ Sym2.map (fun w : V ↦ (Sum.inl w : V ⊕ V)) (eLower : Sym2 V) := by
      rw [← coe_doubleCoverLowerEdge_eq_map (G := G) eLower]
      rw [hEq]
      simp [doubleCoverVerticalEdge, Sym2.mem_iff]
    rcases (Sym2.mem_map).1 hmem with ⟨w, -, hw⟩
    cases hw
  have hUpperVerticalDisj : Disjoint upperCutEdges verticalCutEdges := by
    -- An upper horizontal edge cannot be a mixed vertical edge.
    rw [Finset.disjoint_left]
    intro de hdeUpper hdeVertical
    rcases Finset.mem_image.mp hdeUpper with ⟨eUpper, -, hdeUpperEq⟩
    rcases Finset.mem_image.mp hdeVertical with ⟨v, -, hdeVerticalEq⟩
    have hEq :
        doubleCoverUpperEdge (G := G) eUpper = doubleCoverVerticalEdge (G := G) v :=
      hdeUpperEq.trans hdeVerticalEq.symm
    have hmem :
        Sum.inl v ∈ Sym2.map (fun w : V ↦ (Sum.inr w : V ⊕ V)) (eUpper : Sym2 V) := by
      rw [← coe_doubleCoverUpperEdge_eq_map (G := G) eUpper]
      rw [hEq]
      simp [doubleCoverVerticalEdge, Sym2.mem_iff]
    rcases (Sym2.mem_map).1 hmem with ⟨w, -, hw⟩
    cases hw
  have hLowerUpperVerticalDisj : Disjoint (lowerCutEdges ∪ upperCutEdges) verticalCutEdges := by
    rw [Finset.disjoint_left]
    intro de hdeHorizontal hdeVertical
    rcases Finset.mem_union.mp hdeHorizontal with hdeLower | hdeUpper
    · exact (Finset.disjoint_left.1 hLowerVerticalDisj) hdeLower hdeVertical
    · exact (Finset.disjoint_left.1 hUpperVerticalDisj) hdeUpper hdeVertical
  have hCutPartition :
      (doubleCoverGraph G).cutEdgeFinset Utilde = (lowerCutEdges ∪ upperCutEdges) ∪ verticalCutEdges := by
    -- Every doubled cut edge is lower, upper, or vertical by the global doubled-edge
    -- classification.
    ext de
    constructor
    · intro hde
      rcases doubleCoverEdge_cases
          (G := G) de with
        (⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨v, rfl⟩)
      · refine Finset.mem_union.mpr <| Or.inl <| Finset.mem_union.mpr <| Or.inl ?_
        exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hde⟩, rfl⟩
      · refine Finset.mem_union.mpr <| Or.inl <| Finset.mem_union.mpr <| Or.inr ?_
        exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hde⟩, rfl⟩
      · refine Finset.mem_union.mpr <| Or.inr ?_
        exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hde⟩, rfl⟩
    · intro hde
      rcases Finset.mem_union.mp hde with hdeHorizontal | hdeVertical
      · rcases Finset.mem_union.mp hdeHorizontal with hdeLower | hdeUpper
        · rcases Finset.mem_image.mp hdeLower with ⟨e, he, hEq⟩
          have hcut :
              doubleCoverLowerEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde :=
            (Finset.mem_filter.mp he).2
          simpa [hEq] using hcut
        · rcases Finset.mem_image.mp hdeUpper with ⟨e, he, hEq⟩
          have hcut :
              doubleCoverUpperEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde :=
            (Finset.mem_filter.mp he).2
          simpa [hEq] using hcut
      · rcases Finset.mem_image.mp hdeVertical with ⟨v, hv, hEq⟩
        have hcut :
            doubleCoverVerticalEdge (G := G) v ∈ (doubleCoverGraph G).cutEdgeFinset Utilde :=
          (Finset.mem_filter.mp hv).2
        simpa [hEq] using hcut
  have hLowerSum :
      lowerCutEdges.sum (doubleCoverLift (G := G) x) =
        (Finset.univ.filter fun e : G.edgeSet ↦
          doubleCoverLowerEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde).sum x := by
    -- Each lower horizontal cut edge contributes the source coordinate on the same source edge.
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl ?_
      intro e he
      rw [doubleCoverLift_lowerEdge]
    · intro e he e' he' hEq
      exact doubleCoverLowerEdge_injective (G := G) hEq
  have hUpperSum :
      upperCutEdges.sum (doubleCoverLift (G := G) x) =
        (Finset.univ.filter fun e : G.edgeSet ↦
          doubleCoverUpperEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde).sum x := by
    -- Each upper horizontal cut edge contributes the same source coordinate.
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl ?_
      intro e he
      rw [doubleCoverLift_upperEdge]
    · intro e he e' he' hEq
      exact doubleCoverUpperEdge_injective (G := G) hEq
  have hVerticalSum :
      verticalCutEdges.sum (doubleCoverLift (G := G) x) =
        (Finset.univ.filter fun v : V ↦
          doubleCoverVerticalEdge (G := G) v ∈ (doubleCoverGraph G).cutEdgeFinset Utilde).sum
          (fun v ↦ doubleCoverLift (G := G) x (doubleCoverVerticalEdge (G := G) v)) := by
    -- The vertical part keeps the original mixed-edge coordinates.
    rw [Finset.sum_image]
    · intro v hv w hw hEq
      exact doubleCoverVerticalEdge_injective (G := G) hEq
  have hVerticalFilter :
      (Finset.univ.filter fun v : V ↦
        doubleCoverVerticalEdge (G := G) v ∈ (doubleCoverGraph G).cutEdgeFinset Utilde) =
        U.toFinite.toFinset := by
    -- The vertical cut edges are exactly the source vertices with exactly one chosen copy.
    ext v
    simp [U, mem_cutEdgeFinset_doubleCoverVerticalEdge_iff]
  have hHorizontalBound :
      (G.cutEdgeFinset U).sum x ≤
        (Finset.univ.filter fun e : G.edgeSet ↦
          doubleCoverLowerEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde).sum x +
        (Finset.univ.filter fun e : G.edgeSet ↦
          doubleCoverUpperEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde).sum x := by
    -- Sum the pointwise horizontal dominance inequality over the source edge set.
    calc
      (G.cutEdgeFinset U).sum x = ∑ e : G.edgeSet, if e ∈ G.cutEdgeFinset U then x e else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ ≤ ∑ e : G.edgeSet,
            ((if doubleCoverLowerEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde then x e else 0) +
              (if doubleCoverUpperEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde then x e else 0)) := by
          refine Finset.sum_le_sum ?_
          intro e he
          simpa [U] using
            (doubleCoverHorizontalCutWeight_ge_sourceCutWeight
              (G := G) (Utilde := Utilde) (hx_nonneg := hx_nonneg) (e := e))
      _ =
          (Finset.univ.filter fun e : G.edgeSet ↦
            doubleCoverLowerEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde).sum x +
          (Finset.univ.filter fun e : G.edgeSet ↦
            doubleCoverUpperEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde).sum x := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  -- Assemble the exact lower/upper/vertical cut partition and compare the horizontal part to the
  -- source cut.
  calc
    ((doubleCoverGraph G).cutEdgeFinset Utilde).sum (doubleCoverLift (G := G) x) =
        lowerCutEdges.sum (doubleCoverLift (G := G) x) +
          upperCutEdges.sum (doubleCoverLift (G := G) x) +
            verticalCutEdges.sum (doubleCoverLift (G := G) x) := by
          rw [hCutPartition]
          rw [Finset.sum_union hLowerUpperVerticalDisj]
          rw [Finset.sum_union hLowerUpperDisj]
    _ =
        (Finset.univ.filter fun e : G.edgeSet ↦
          doubleCoverLowerEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde).sum x +
          (Finset.univ.filter fun e : G.edgeSet ↦
            doubleCoverUpperEdge (G := G) e ∈ (doubleCoverGraph G).cutEdgeFinset Utilde).sum x +
            Finset.sum U.toFinite.toFinset
              (fun v ↦ doubleCoverLift (G := G) x (doubleCoverVerticalEdge (G := G) v)) := by
          rw [hLowerSum, hUpperSum, hVerticalSum, hVerticalFilter]
    _ ≥
        (G.cutEdgeFinset U).sum x +
          Finset.sum U.toFinite.toFinset
            (fun v ↦ doubleCoverLift (G := G) x (doubleCoverVerticalEdge (G := G) v)) := by
          linarith [hHorizontalBound]

/-- Every odd doubled vertex set cuts at least one unit of the lifted
weight. -/
private lemma doubleCoverLift_cutLowerBound_of_odd
    {x : G.edgeSet → ℝ} (hx : x ∈ matchingConstraintSet G)
    (Utilde : Set (V ⊕ V)) (hOdd : Odd Utilde.ncard) :
    1 ≤ ((doubleCoverGraph G).cutEdgeFinset Utilde).sum (doubleCoverLift (G := G) x) := by
  let U : Set V := {v : V | (Sum.inl v ∈ Utilde) ≠ (Sum.inr v ∈ Utilde)}
  rcases (SimpleGraph.mem_matchingConstraintSet_iff (G := G) (x := x)).1 hx with
    ⟨hx_nonneg, -, hx_odd⟩
  have hUOdd : Odd U.ncard := by
    simpa [U] using odd_sourceSplitSet_of_doubleCoverOdd Utilde hOdd
  have hSourceOdd :
      (G.inducedEdgeCoordFinset U).sum x ≤ ((U.ncard : ℝ) - 1) / 2 := hx_odd U hUOdd
  have hCutDom :
      (G.cutEdgeFinset U).sum x +
          Finset.sum U.toFinite.toFinset
            (fun v ↦ doubleCoverLift (G := G) x (doubleCoverVerticalEdge (G := G) v)) ≤
        ((doubleCoverGraph G).cutEdgeFinset Utilde).sum (doubleCoverLift (G := G) x) := by
    simpa [U] using
      (doubleCoverCutWeight_ge_sourceCutAddSplitVertical
        (G := G) (Utilde := Utilde) (x := x) hx_nonneg)
  have hSourceBound :
      1 ≤
        (G.cutEdgeFinset U).sum x +
          Finset.sum U.toFinite.toFinset
            (fun v ↦ doubleCoverLift (G := G) x (doubleCoverVerticalEdge (G := G) v)) := by
    -- Rewrite the vertical contribution to the textbook `|U| - 2 x(E[U]) - x(δ(U))` formula.
    rw [doubleCoverLift_verticalSum_eq (G := G) x U]
    linarith
  linarith

/-- The doubled lift satisfies the perfect matching constraints if it satisfies the
matching constraints on the doubled graph and has unit incident weight at each vertex. -/
private lemma doubleCoverLift_mem_perfectConstraints_of_degree_one
    {x : G.edgeSet → ℝ}
    (hxMatch : doubleCoverLift (G := G) x ∈ matchingConstraintSet (doubleCoverGraph G))
    (hx_deg : ∀ w : V ⊕ V,
      (Finset.univ.filter
        fun e : (doubleCoverGraph G).edgeSet ↦
          (e : Sym2 (V ⊕ V)) ∈ (doubleCoverGraph G).incidenceFinset w).sum
            (doubleCoverLift (G := G) x) = 1) :
    doubleCoverLift (G := G) x ∈ perfectMatchingConstraintSet (doubleCoverGraph G) := by
  refine mem_perfectMatchingConstraintSet_of_degree_one
    (G := doubleCoverGraph G) (x := doubleCoverLift (G := G) x) hxMatch ?_
  intro w
  simpa using hx_deg w

/-- The lift of a feasible matching vector satisfies the perfect matching constraints
on the doubled graph. -/
private lemma doubleCoverLift_mem_perfectMatchingConstraintSet
    {x : G.edgeSet → ℝ} (hx : x ∈ matchingConstraintSet G) :
    doubleCoverLift (G := G) x ∈ perfectMatchingConstraintSet (doubleCoverGraph G) := by
  have hnonneg : ∀ e : (doubleCoverGraph G).edgeSet, 0 ≤ doubleCoverLift (G := G) x e :=
    doubleCoverLift_nonneg (G := G) hx
  have hdeg :
      ∀ w : V ⊕ V,
        (Finset.univ.filter
          fun e : (doubleCoverGraph G).edgeSet ↦
            (e : Sym2 (V ⊕ V)) ∈ (doubleCoverGraph G).incidenceFinset w).sum
              (doubleCoverLift (G := G) x) = 1 :=
    doubleCoverLift_incidenceSum_eq_one (G := G) hx
  rw [SimpleGraph.mem_perfectMatchingConstraintSet_iff]
  refine ⟨hnonneg, ?_, ?_⟩
  · intro w
    simpa using hdeg w
  intro Utilde hOdd
  -- The odd-cut lower bound is exactly the remaining doubled perfect-feasibility condition.
  exact doubleCoverLift_cutLowerBound_of_odd (G := G) hx Utilde hOdd

/-- The doubled lift of a point in `matchingConstraintSet G` again
satisfies the matching constraints on the doubled graph. -/
private lemma doubleCoverLift_mem_matchingConstraintSet
    {x : G.edgeSet → ℝ} (hx : x ∈ matchingConstraintSet G) :
    doubleCoverLift (G := G) x ∈ matchingConstraintSet (doubleCoverGraph G) := by
  -- Forget the doubled perfect-matching degree equations down to ordinary matching constraints.
  exact mem_matchingConstraints_of_mem_perfectConstraints (G := doubleCoverGraph G)
    (doubleCoverLift_mem_perfectMatchingConstraintSet (G := G) hx)

/-- The lift of a feasible vector belongs to the perfect matching polytope whenever
the doubled perfect matching constraint set is contained in that polytope. -/
private lemma doubleCoverLift_mem_perfectPolytope_of_subset
    {x : G.edgeSet → ℝ} (hx : x ∈ matchingConstraintSet G)
    (hbridge :
      perfectMatchingConstraintSet (doubleCoverGraph G) ⊆
        perfectMatchingPolytope (doubleCoverGraph G)) :
    doubleCoverLift (G := G) x ∈ perfectMatchingPolytope (doubleCoverGraph G) := by
  exact hbridge (doubleCoverLift_mem_perfectMatchingConstraintSet (G := G) hx)

omit [Fintype V] in
/-- Lower-copy adjacency in a doubled subgraph projects to adjacency in
the original graph. -/
private lemma lowerCopySubgraphAdj_sub {M : (doubleCoverGraph G).Subgraph} {u v : V}
    (h : M.Adj (Sum.inl u) (Sum.inl v)) :
    G.Adj u v := by
  simpa [doubleCoverGraph, doubleCoverAdj] using M.adj_sub h

/-- The lower copy of a doubled subgraph is a subgraph of `G`. -/
private def lowerCopySubgraph (M : (doubleCoverGraph G).Subgraph) : G.Subgraph :=
  { verts := {v : V | ∃ w : V, M.Adj (Sum.inl v) (Sum.inl w)}
    Adj := fun u v ↦ M.Adj (Sum.inl u) (Sum.inl v)
    adj_sub := fun h ↦ lowerCopySubgraphAdj_sub (G := G) (M := M) h
    edge_vert := fun h ↦ ⟨_, h⟩
    symm := ⟨fun _ _ h ↦ h.symm⟩ }

omit [Fintype V] in
/-- Projecting a matching on the doubled graph to the lower copy keeps
the matching property. -/
private lemma lowerCopySubgraph_isMatching_of_isMatching
    {M : (doubleCoverGraph G).Subgraph} (hM : M.IsMatching) :
    (lowerCopySubgraph (G := G) M).IsMatching := by
  intro v hv
  rcases hv with ⟨w, hvw⟩
  have hv_mem : Sum.inl v ∈ M.verts := by
    exact Subgraph.mem_verts_of_mem_edge (Subgraph.mem_edgeSet.2 hvw) (by simp)
  obtain ⟨q, hvq, huniq⟩ := hM hv_mem
  refine ⟨w, hvw, ?_⟩
  intro w' hw'
  have hwq : Sum.inl w' = q := huniq _ hw'
  have hwq' : Sum.inl w = q := huniq _ hvw
  exact Sum.inl.inj (hwq.trans hwq'.symm)

omit [Fintype V] in
/-- Evaluating a doubled subgraph incidence vector on a lower horizontal
edge is exactly the source incidence coordinate of the projected lower-copy subgraph. -/
private lemma lowerCopySubgraph_edgeIncidenceVector_apply
    (M : (doubleCoverGraph G).Subgraph) (e : G.edgeSet) :
    M.edgeIncidenceVector ℝ (doubleCoverLowerEdge (G := G) e) =
      (lowerCopySubgraph (G := G) M).edgeIncidenceVector ℝ e := by
  -- Both sides are the `0/1` indicator of the same lower-horizontal edge membership.
  by_cases h :
      (doubleCoverLowerEdge (G := G) e).1 ∈ M.edgeSet
  · have hLower : e.1 ∈ (lowerCopySubgraph (G := G) M).edgeSet := by
      rw [← e.1.out_eq, Subgraph.mem_edgeSet]
      simpa [lowerCopySubgraph, doubleCoverLowerEdge] using h
    simp [SimpleGraph.Subgraph.edgeIncidenceVector_apply, h, hLower]
  · have hLower : e.1 ∉ (lowerCopySubgraph (G := G) M).edgeSet := by
      rw [← e.1.out_eq, Subgraph.mem_edgeSet]
      simpa [lowerCopySubgraph, doubleCoverLowerEdge] using h
    simp [SimpleGraph.Subgraph.edgeIncidenceVector_apply, h, hLower]

/-- Any convex decomposition of `doubleCoverLift x` by perfect matchings
of the doubled graph projects to a convex decomposition of `x` by matchings of `G`. -/
private lemma mem_matchingPolytope_of_lift_mem_perfectPolytope
    {x : G.edgeSet → ℝ}
    (hxDouble : doubleCoverLift (G := G) x ∈ perfectMatchingPolytope (doubleCoverGraph G)) :
    x ∈ matchingIncidencePolytope G := by
  rw [SimpleGraph.perfectMatchingPolytope, mem_convexHull_iff_exists_fintype] at hxDouble
  rcases hxDouble with ⟨ι, _, w, z, hw_nonneg, hw_sum, hz, hz_sum⟩
  have hz' :
      ∀ i, ∃ M : (doubleCoverGraph G).Subgraph,
        M.IsPerfectMatching ∧ z i = M.edgeIncidenceVector ℝ := by
    intro i
    simpa using hz i
  choose M hM hVec using hz'
  let zLower : ι → G.edgeSet → ℝ :=
    fun i ↦ (lowerCopySubgraph (G := G) (M i)).edgeIncidenceVector ℝ
  have hz_sum_lower : ∑ i, w i • zLower i = x := by
    -- Compare the projected barycenter at each source edge with the doubled barycenter on the
    -- corresponding lower horizontal edge.
    ext e
    calc
      (∑ i, w i • zLower i) e =
          (∑ i, w i • z i) (doubleCoverLowerEdge (G := G) e) := by
            calc
              (∑ i, w i • zLower i) e =
                  ∑ i, w i * zLower i e := by
                    simp [zLower, Pi.smul_apply, smul_eq_mul]
              _ =
                  ∑ i,
                    w i *
                      ((M i).edgeIncidenceVector ℝ
                        (doubleCoverLowerEdge (G := G) e)) := by
                          refine Finset.sum_congr rfl ?_
                          intro i hi
                          rw [lowerCopySubgraph_edgeIncidenceVector_apply
                            (G := G) (M := M i) e]
              _ = ∑ i, w i * z i (doubleCoverLowerEdge (G := G) e) := by
                    refine Finset.sum_congr rfl ?_
                    intro i hi
                    rw [hVec i]
              _ = (∑ i, w i • z i) (doubleCoverLowerEdge (G := G) e) := by
                    simp [Pi.smul_apply, smul_eq_mul]
      _ = doubleCoverLift (G := G) x (doubleCoverLowerEdge (G := G) e) := by
            simpa using congrFun hz_sum (doubleCoverLowerEdge (G := G) e)
      _ = x e := doubleCoverLift_lowerEdge (G := G) x e
  rw [SimpleGraph.matchingIncidencePolytope, mem_convexHull_iff_exists_fintype]
  refine ⟨ι, inferInstance, w, zLower, hw_nonneg, hw_sum, ?_, hz_sum_lower⟩
  intro i
  refine ⟨lowerCopySubgraph (G := G) (M i), ?_, rfl⟩
  -- Projecting a doubled perfect matching to the lower copy preserves the matching property.
  exact lowerCopySubgraph_isMatching_of_isMatching (G := G) (M := M i) (hM i).1

/-- Any equality
`perfectMatchingPolytope H = perfectMatchingConstraintSet H` immediately yields the reverse
inclusion `perfectMatchingConstraintSet H ⊆ perfectMatchingPolytope H`. -/
private lemma perfectConstraints_subset_perfectPolytope_of_eq
    {W : Type u} [Fintype W] (H : SimpleGraph W)
    (hEq : perfectMatchingPolytope H = perfectMatchingConstraintSet H) :
    perfectMatchingConstraintSet H ⊆ perfectMatchingPolytope H := by
  intro y hy
  -- Rewrite the target owner through the equality theorem and keep the original membership.
  rw [hEq]
  exact hy

/-- Any bridge
`matchingConstraintSet H ⊆ matchingIncidencePolytope H` upgrades perfect-matching constraints to the
perfect-matching polytope. -/
private lemma perfectConstraints_subset_perfectPolytope_of_matching_subset
    {W : Type u} [Fintype W] (H : SimpleGraph W)
    (hMatchingBridge : matchingConstraintSet H ⊆ matchingIncidencePolytope H) :
    perfectMatchingConstraintSet H ⊆ perfectMatchingPolytope H := by
  intro y hy
  -- First forget the perfect degree equalities down to ordinary matching constraints.
  have hyMatching : y ∈ matchingConstraintSet H :=
    mem_matchingConstraints_of_mem_perfectConstraints (G := H) hy
  -- Then combine the matching-polytope bridge with the local perfect-upgrade lemma.
  exact
    mem_perfectMatchingPolytope_of_mem_matching_and_constraints
      (G := H) (hMatchingBridge hyMatching) hy

/-- Specializing the doubled perfect-matching equality theorem produces
exactly the doubled reverse inclusion consumed by the projection argument. -/
private lemma doubleCoverPerfectConstraints_subset_polytope_of_eq
    (hEqDouble :
      perfectMatchingPolytope (doubleCoverGraph G) =
        perfectMatchingConstraintSet (doubleCoverGraph G)) :
    perfectMatchingConstraintSet (doubleCoverGraph G) ⊆
      perfectMatchingPolytope (doubleCoverGraph G) := by
  -- Specialize the generic equality-to-subset bridge at the doubled graph.
  exact perfectConstraints_subset_perfectPolytope_of_eq
    (H := doubleCoverGraph G) hEqDouble

/-- The lift of a feasible vector belongs to the perfect matching polytope if that
polytope equals the perfect matching constraint set on the doubled graph. -/
private lemma doubleCoverLift_mem_perfectPolytope_of_eq
    {x : G.edgeSet → ℝ} (hx : x ∈ matchingConstraintSet G)
    (hEq :
      perfectMatchingPolytope (doubleCoverGraph G) =
        perfectMatchingConstraintSet (doubleCoverGraph G)) :
    doubleCoverLift (G := G) x ∈ perfectMatchingPolytope (doubleCoverGraph G) := by
  -- First turn the equality theorem into the required doubled perfect-constraint bridge.
  have hdoubleBridge :
      perfectMatchingConstraintSet (doubleCoverGraph G) ⊆
        perfectMatchingPolytope (doubleCoverGraph G) :=
    doubleCoverPerfectConstraints_subset_polytope_of_eq (G := G) hEq
  -- Then feed that bridge into the already-verified doubled-cover feasibility theorem.
  simpa using
    doubleCoverLift_mem_perfectPolytope_of_subset
      (G := G) (x := x) hx hdoubleBridge

/-- A feasible edge vector lies in the matching polytope if perfect feasibility on
the doubled graph implies membership in its perfect matching polytope. -/
private lemma mem_matchingPolytope_of_feasible_of_doublePerfectSubset
    {x : G.edgeSet → ℝ} (hx : x ∈ matchingConstraintSet G)
    (hdoubleBridge :
      perfectMatchingConstraintSet (doubleCoverGraph G) ⊆
        perfectMatchingPolytope (doubleCoverGraph G)) :
    x ∈ matchingIncidencePolytope G := by
  let xDouble : (doubleCoverGraph G).edgeSet → ℝ := doubleCoverLift (G := G) x
  have hxDouble_poly : xDouble ∈ perfectMatchingPolytope (doubleCoverGraph G) := by
    -- The local doubled-cover package already lands in doubled perfect constraints; the only
    -- upstream input still needed is the bridge into the doubled perfect-matching polytope.
    simpa [xDouble] using
      doubleCoverLift_mem_perfectPolytope_of_subset
        (G := G) (x := x) hx hdoubleBridge
  -- Project the doubled perfect-matching decomposition back along the lower copy of `G`.
  simpa [xDouble] using
    mem_matchingPolytope_of_lift_mem_perfectPolytope
      (G := G) (x := x) hxDouble_poly

/-- Once the doubled graph satisfies the perfect-matching polytope
theorem, the entire doubled-cover argument is complete and projects back to `matchingIncidencePolytope G`.
-/
private lemma mem_matchingPolytope_of_feasible_of_doublePerfectEq
    {x : G.edgeSet → ℝ} (hx : x ∈ matchingConstraintSet G)
    (hEqDouble :
      perfectMatchingPolytope (doubleCoverGraph G) =
        perfectMatchingConstraintSet (doubleCoverGraph G)) :
    x ∈ matchingIncidencePolytope G := by
  -- First weaken the doubled equality theorem to the only bridge consumed by the projection step.
  have hdoubleBridge :
      perfectMatchingConstraintSet (doubleCoverGraph G) ⊆
        perfectMatchingPolytope (doubleCoverGraph G) :=
    doubleCoverPerfectConstraints_subset_polytope_of_eq (G := G) hEqDouble
  -- Then invoke the bridge-based projection lemma.
  exact mem_matchingPolytope_of_feasible_of_doublePerfectSubset
    (G := G) hx hdoubleBridge

/-- The matching constraint set is contained in the matching polytope if the perfect
matching constraint set on the doubled graph is contained in its perfect matching polytope. -/
private lemma constraints_subset_matchingPolytope_of_doublePerfectSubset
    (hdoubleBridge :
      perfectMatchingConstraintSet (doubleCoverGraph G) ⊆
        perfectMatchingPolytope (doubleCoverGraph G)) :
    matchingConstraintSet G ⊆ matchingIncidencePolytope G := by
  intro x hx
  -- Apply the already-assembled doubled-cover projection to each feasible source point.
  exact mem_matchingPolytope_of_feasible_of_doublePerfectSubset
    (G := G) hx hdoubleBridge

/-- A feasible matching vector belongs to the matching polytope by projection from
the perfect matching polytope of the doubled graph. -/
private lemma mem_matchingPolytope_of_feasible_viaDoubleCover
    {x : G.edgeSet → ℝ} (hx : x ∈ matchingConstraintSet G) :
    x ∈ matchingIncidencePolytope G := by
  -- Apply the perfect-matching inclusion to the doubled graph.
  have hdoubleBridge :
      perfectMatchingConstraintSet (doubleCoverGraph G) ⊆
        perfectMatchingPolytope (doubleCoverGraph G) := by
    exact perfectMatchingConstraintSet_subset_perfectMatchingPolytope
      (G := doubleCoverGraph G)
  exact mem_matchingPolytope_of_feasible_of_doublePerfectSubset
    (G := G) hx hdoubleBridge

/-- Every nonintegral extreme point of the matching constraint set belongs to the
matching polytope by projection from the doubled graph. -/
private lemma mem_matchingPolytope_of_noninteger_constraintExtreme
    {x : G.edgeSet → ℝ}
    (hx : x ∈ (matchingConstraintSet G).extremePoints ℝ)
    (_hxNotInt : x ∉ Set.range (fun z : G.edgeSet → ℤ ↦ Int.cast ∘ z)) :
    x ∈ matchingIncidencePolytope G := by
  -- Feasibility suffices by the perfect-matching inclusion on the doubled graph.
  exact mem_matchingPolytope_of_feasible_viaDoubleCover
    (G := G) (extremePoints_subset hx)

/-- Every edge vector satisfying the matching constraints belongs to the convex hull
of matching incidence vectors. -/
lemma matchingConstraintSet_subset_matchingPolytope :
    matchingConstraintSet G ⊆ matchingIncidencePolytope G := by
  exact constraints_subset_matchingPolytope_of_nonintegerExtreme
    (G := G)
    (fun hx hxNotInt ↦
      mem_matchingPolytope_of_noninteger_constraintExtreme
        (G := G) hx hxNotInt)

/-- Equality of the perfect matching polytope and constraint set on the doubled graph
implies that every feasible matching vector on `G` belongs to its matching polytope. -/
private lemma constraints_subset_matchingPolytope_of_doublePerfectEq
    (hEqDouble :
      perfectMatchingPolytope (doubleCoverGraph G) =
        perfectMatchingConstraintSet (doubleCoverGraph G)) :
    matchingConstraintSet G ⊆ matchingIncidencePolytope G := by
  intro x hx
  -- Package the doubled-cover projection at subset level so later consumers only need the
  -- doubled equality theorem itself.
  exact mem_matchingPolytope_of_feasible_of_doublePerfectEq
    (G := G) hx hEqDouble

/-- Equality of the perfect matching polytope and constraint set on the doubled graph
implies equality of the matching polytope and matching constraint set on `G`. -/
private lemma matchingPolytope_eq_constraints_of_doublePerfectEq
    (hEqDouble :
      perfectMatchingPolytope (doubleCoverGraph G) =
        perfectMatchingConstraintSet (doubleCoverGraph G)) :
    matchingIncidencePolytope G = matchingConstraintSet G := by
  refine le_antisymm ?_ ?_
  · -- The forward inclusion is independent of the doubled-cover reduction.
    exact matchingPolytope_subset_matchingConstraintSet (G := G)
  · -- Reuse the subset-level projection bridge to avoid duplicating the doubled-cover wiring.
    exact constraints_subset_matchingPolytope_of_doublePerfectEq
      (G := G) hEqDouble

/-- The matching polytope of a finite simple graph consists exactly of the nonnegative edge
vectors with incident weight at most one at each vertex and induced weight at most
`(|S| - 1) / 2` on every odd vertex set `S`. -/
theorem matchingPolytope_eq_matchingConstraintSet :
    matchingIncidencePolytope G = matchingConstraintSet G := by
  refine le_antisymm ?_ ?_
  · -- The forward inclusion is the generator-feasibility half of the theorem.
    exact matchingPolytope_subset_matchingConstraintSet (G := G)
  · exact matchingConstraintSet_subset_matchingPolytope (G := G)

end SimpleGraph

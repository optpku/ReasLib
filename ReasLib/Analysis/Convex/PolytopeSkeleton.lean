/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Edge
public import ReasLib.Analysis.Convex.MatrixPolyhedron
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# The skeleton graph of a polytope

The skeleton is the simple graph whose vertices are extreme points and
whose adjacency relation is given by edges of the set. For a polyhedron,
distinct extreme points are adjacent exactly when their midpoint lies on
no segment joining two points of the polyhedron outside their own segment.

The module also gives criteria for minimizing a linear objective over a
subset of vertices. A global minimizing vertex suffices when it belongs
to the subset. A minimizing neighbor suffices when all neighbors belong
to the subset and each vertex in the subset has objective value at least
that of some neighbor.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 3.11 and 3.18.
-/

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The skeleton of a set `P` is the simple graph on its extreme points. Two distinct vertices
are joined exactly when the segment between them is an edge of `P`. -/
@[expose] public def Set.polytopeSkeleton (P : Set E) : SimpleGraph (P.extremePoints ℝ) :=
  SimpleGraph.fromRel fun v w ↦ IsEdgeOf P (segment ℝ (v : E) (w : E))

/-- Two vertices of the polytope skeleton are adjacent exactly when they are distinct and the segment
between them is an edge of `P`. -/
public theorem Set.polytopeSkeleton_adj_iff {P : Set E} {v w : P.extremePoints ℝ} :
    P.polytopeSkeleton.Adj v w ↔ v ≠ w ∧ IsEdgeOf P (segment ℝ (v : E) (w : E)) := by
  rw [polytopeSkeleton, SimpleGraph.fromRel_adj]
  simp only [IsEdgeOf.segment_symm (v := (w : E)) (w := (v : E)), or_self]

/-- Two distinct extreme points of a polyhedron `P` are adjacent in its skeleton exactly when
their midpoint lies on no closed segment joining two points of `P` outside the segment
between the extreme points. -/
public theorem Set.polytopeSkeleton_adj_iff_midpoint_notMem_segment
    {n : ℕ} {P : Set (Fin n → ℝ)} {v w : Fin n → ℝ} (hP : is_polyhedron P)
    (hv : v ∈ P.extremePoints ℝ) (hw : w ∈ P.extremePoints ℝ) (hvw : v ≠ w) :
    (Set.polytopeSkeleton P).Adj ⟨v, hv⟩ ⟨w, hw⟩ ↔
      ∀ x ∈ P \ segment ℝ v w, ∀ y ∈ P \ segment ℝ v w, midpoint ℝ v w ∉ segment ℝ x y := by
  have hconvexP : Convex ℝ P := is_polyhedron.convex hP
  rw [Set.polytopeSkeleton_adj_iff]
  constructor
  · rintro ⟨_, hEdge⟩
    -- Rewrite adjacency to an extreme-segment statement, then apply the midpoint obstruction.
    have hExtreme : IsExtreme ℝ P (segment ℝ v w) := (IsEdgeOf.segment_iff hvw).1 hEdge
    exact
      (Convex.isExtreme_segment_iff_midpoint_notMem_segment
        hconvexP hv hw hvw).1 hExtreme
  · intro hmidpoint
    -- The converse uses the packaged midpoint-obstruction-to-extremality implication.
    refine ⟨?_, ?_⟩
    · intro hEq
      exact hvw (congrArg Subtype.val hEq)
    · have hExtreme : IsExtreme ℝ P (segment ℝ v w) :=
        (Convex.isExtreme_segment_iff_midpoint_notMem_segment
          hconvexP hv hw hvw).2 hmidpoint
      exact (IsEdgeOf.segment_iff hvw).2 hExtreme

/-- If a global minimizing vertex of `P` already lies in `S`, then it is optimal for the objective
restricted to `S`. -/
public theorem Set.vertex_min_on_subset_of_global
    {n : ℕ}
    {P : Set (Fin n → ℝ)}
    {S : Set (P.extremePoints ℝ)}
    (c : Fin n → ℝ)
    {v : P.extremePoints ℝ}
    (hvmin : ∀ x : P.extremePoints ℝ, c ⬝ᵥ v ≤ c ⬝ᵥ x)
    (hvS : v ∈ S) :
    v ∈ S ∧ ∀ x ∈ S, c ⬝ᵥ v ≤ c ⬝ᵥ x := by
  refine ⟨hvS, ?_⟩
  intro x hxS
  exact hvmin x

/-- If every neighbor of `v` belongs to `S` and each vertex in `S` has objective value at
least that of some neighbor of `v`, then a minimizing neighbor `v'` belongs to `S` and
minimizes the objective over `S`. -/
public theorem Set.vertex_min_on_subset_of_adjacent
    {n : ℕ}
    (P : Set (Fin n → ℝ))
    (S : Set (P.extremePoints ℝ))
    (c : Fin n → ℝ)
    {v v' : P.extremePoints ℝ}
    (hcover : ∀ ⦃y : P.extremePoints ℝ⦄, (Set.polytopeSkeleton P).Adj v y → y ∈ S)
    (hv'adj : (Set.polytopeSkeleton P).Adj v v')
    (hv'min : ∀ y : P.extremePoints ℝ, (Set.polytopeSkeleton P).Adj v y → c ⬝ᵥ v' ≤ c ⬝ᵥ y)
    (hdom : ∀ x ∈ S, ∃ y : P.extremePoints ℝ, (Set.polytopeSkeleton P).Adj v y ∧ c ⬝ᵥ y ≤ c ⬝ᵥ x) :
    v' ∈ S ∧ ∀ x ∈ S, c ⬝ᵥ v' ≤ c ⬝ᵥ x := by
  refine ⟨hcover hv'adj, ?_⟩
  intro x hxS
  rcases hdom x hxS with ⟨y, hyadj, hyx⟩
  exact (hv'min y hyadj).trans hyx

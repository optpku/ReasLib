module

public import ReasLib.Analysis.Convex.Edge
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Matrix.Mul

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

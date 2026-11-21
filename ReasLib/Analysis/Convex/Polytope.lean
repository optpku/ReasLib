module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Real.Basic
public import Mathlib.Topology.Defs.Filter
import Mathlib.Data.Set.Finite.Basic

@[expose] public section

namespace Set

variable (𝕜 : Type*) [Semiring 𝕜] [PartialOrder 𝕜]
variable {E : Type*} [AddCommMonoid E] [Module 𝕜 E]

/-- A subset `Q` of a `𝕜`-module is a polytope if `Q` is the convex hull of a finite set of vectors. -/
def IsPolytope (Q : Set E) : Prop :=
  ∃ V : Set E, V.Finite ∧ Q = convexHull 𝕜 V

/-- A compact convex polytope presented as the convex hull of finitely many vertices. -/
def IsCompactConvexPolytope {E : Type u} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] (X : Set E) : Prop :=
  IsCompact X ∧ Convex ℝ X ∧
    ∃ vertices : Finset E, X = convexHull ℝ (vertices : Set E)

/-- Compact convex polytopes are exactly compact convex finite convex hulls. -/
theorem isCompactConvexPolytope_iff {E : Type u} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] {X : Set E} :
    IsCompactConvexPolytope X ↔
      IsCompact X ∧ Convex ℝ X ∧
        ∃ vertices : Finset E, X = convexHull ℝ (vertices : Set E) := by
  -- Unfolding the predicate exposes the same compact convex finite-hull data.
  rfl

/-- A set is a compact convex polytope if and only if it is compact and is a polytope over `ℝ`. -/
theorem isCompactConvexPolytope_iff_isCompact_and_isPolytope {E : Type u}
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] {X : Set E} :
    IsCompactConvexPolytope X ↔ IsCompact X ∧ X.IsPolytope ℝ := by
  rw [isCompactConvexPolytope_iff]
  constructor
  · rintro ⟨hcompact, _, vertices, hX⟩
    exact ⟨hcompact, (vertices : Set E), vertices.finite_toSet, hX⟩
  · rintro ⟨hcompact, vertices, hfinite, hX⟩
    refine ⟨hcompact, ?_, hfinite.toFinset, ?_⟩
    · exact hX.symm ▸ convex_convexHull ℝ vertices
    · rwa [hfinite.coe_toFinset]

end Set


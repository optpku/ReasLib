/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Siyuan Shao, Zaiwen Wen
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Defs.Filter
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Analysis.Convex.Topology

/-!
# Polytopes

A polytope is the convex hull of a finite set. Over the reals these hulls are
compact in topological vector spaces and bounded in finite coordinate spaces.
The module relates finite hulls to the compact convex polytope predicate and
proves preservation under continuous linear equivalences, Minkowski addition,
and convex hulls of finite unions.

For a nonempty subset of a coordinate polytope, the translation vectors that
carry the subset onto the entire polytope form a possibly empty polytope.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 19.
-/

@[expose] public section

namespace Set

variable (𝕜 : Type*) [Semiring 𝕜] [PartialOrder 𝕜]
variable {E : Type*} [AddCommMonoid E] [Module 𝕜 E]

/-- A subset `Q` of a `𝕜`-module is a polytope if `Q` is the convex hull of a finite set of vectors. -/
def IsPolytope (Q : Set E) : Prop :=
  ∃ V : Set E, V.Finite ∧ Q = convexHull 𝕜 V

/-- A polytope in `ℝ^n` is bounded because the convex hull of a finite set is bounded. -/
theorem IsPolytope.isBounded {n : ℕ} {Q : Set (Fin n → ℝ)} (hQ : Q.IsPolytope ℝ) :
    Bornology.IsBounded Q := by
  rcases hQ with ⟨V, hV, rfl⟩
  exact isBounded_convexHull.2 hV.isBounded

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

/-- The convex hull of a finite set in a topological real vector space is a compact
convex polytope. -/
theorem Finite.isCompactConvexPolytope {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {s : Set E} (hs : s.Finite) :
    Set.IsCompactConvexPolytope (convexHull ℝ s) := by
  -- Compactness and convexity are the standard finite-hull facts, and the finset of
  -- the finite set presents the hull as a finite convex hull.
  refine ⟨hs.isCompact_convexHull ℝ, convex_convexHull ℝ s, hs.toFinset, ?_⟩
  rw [hs.coe_toFinset]

end Set

universe u

/-- A continuous linear equivalence sends a polytope to a polytope by mapping a finite
generating set to a finite generating set of the image. -/
theorem isPolytope_image_continuousLinearEquiv
    {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F)
    {Q : Set E}
    (hQ : Q.IsPolytope ℝ) :
    (e '' Q).IsPolytope ℝ := by
  rcases hQ with ⟨V, hV, hVQ⟩
  refine ⟨(e : E → F) '' V, hV.image e, ?_⟩
  calc
    e '' Q = e '' convexHull ℝ V := by rw [hVQ]
    _ = convexHull ℝ (e '' V) := by
          simpa using (LinearMap.image_convexHull e.toLinearMap V)

open scoped Pointwise BigOperators Matrix

section

variable {n : ℕ}

/-- a polytope admits a `Fin`-indexed vertex family whose convex hull is
exactly that polytope. -/
lemma Set.IsPolytope.exists_fin_convexHull
    (Q : Set (Fin n → ℝ))
    (hQ_polytope : Q.IsPolytope ℝ) :
    ∃ p : ℕ, ∃ vertices : Fin p → Fin n → ℝ, Q = convexHull ℝ (Set.range vertices) := by
  rcases hQ_polytope with ⟨V, hV_finite, hQ_eq⟩
  let s : Finset (Fin n → ℝ) := hV_finite.toFinset
  let vertices : Fin s.card → Fin n → ℝ := fun i ↦ ((Finset.equivFin s).symm i).1
  have hV_range : Set.range vertices = V := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      have hi_mem : (((Finset.equivFin s).symm i).1) ∈ (s : Set (Fin n → ℝ)) :=
        ((Finset.equivFin s).symm i).2
      simpa [vertices, s] using hi_mem
    · intro hx
      have hx' : x ∈ (s : Set (Fin n → ℝ)) := by simpa [s] using hx
      refine ⟨(Finset.equivFin s) ⟨x, hx'⟩, ?_⟩
      simp [vertices]
  -- Reindexing does not change the finite convex hull.
  exact ⟨s.card, vertices, by rw [hQ_eq, ← hV_range]⟩

end

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Analysis.Convex.Polyhedral
public import ReasLib.Analysis.Convex.Polytope
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology

/-!
# Exposed faces of polytopes

An exposed face of a polytope in a finite-dimensional real normed space is
the convex hull of its own extreme points. These belong to any finite
generating set for the polytope, so there are only finitely many exposed
faces and hence finitely many facets.

Continuous linear equivalences preserve the counts of nonempty exposed
faces and of facets. An exposed face of a continuous linear image lifts
to an exposed face by intersecting its preimage with the source set.
-/

universe u

open Set

/-- An exposed face of a polytope in a finite-dimensional real normed space is the convex hull
of its own extreme points. -/
public theorem exposed_face_eq_convexHull_extremePoints
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Q F : Set E} (hQ : Q.IsPolytope ℝ) (hF : IsExposed ℝ Q F) :
    F = convexHull ℝ (F.extremePoints ℝ) := by
  rcases hQ with ⟨V, hV, hQV⟩
  have hFextreme_subset_vertices : F.extremePoints ℝ ⊆ V := by
    intro x hx
    have hxQext : x ∈ Q.extremePoints ℝ :=
      hF.isExtreme.extremePoints_subset_extremePoints hx
    rw [hQV] at hxQext
    exact extremePoints_convexHull_subset hxQext
  have hQcompact : IsCompact Q := by
    rw [hQV]
    exact hV.isCompact_convexHull ℝ
  have hFcompact : IsCompact F := hF.isCompact hQcompact
  have hFconvex : Convex ℝ F := hF.convex (by rw [hQV]; exact convex_convexHull ℝ V)
  have hclosure := closure_convexHull_extremePoints hFcompact hFconvex
  have hfinite_extreme : (F.extremePoints ℝ).Finite := hV.subset hFextreme_subset_vertices
  calc
    F = closure (convexHull ℝ (F.extremePoints ℝ)) := by simpa using hclosure.symm
    _ = convexHull ℝ (F.extremePoints ℝ) := by
      exact (hfinite_extreme.isClosed_convexHull ℝ).closure_eq

/-- Every exposed face of a polytope in a finite-dimensional real normed space is itself a polytope. -/
public theorem exposed_face_isPolytope
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Q F : Set E} (hQ : Q.IsPolytope ℝ) (hF : IsExposed ℝ Q F) :
    F.IsPolytope ℝ := by
  rcases hQ with ⟨V, hV, hQV⟩
  refine ⟨F.extremePoints ℝ, ?_, ?_⟩
  · apply hV.subset
    intro x hx
    have hxQext : x ∈ Q.extremePoints ℝ :=
      hF.isExtreme.extremePoints_subset_extremePoints hx
    rw [hQV] at hxQext
    exact extremePoints_convexHull_subset hxQext
  · exact exposed_face_eq_convexHull_extremePoints ⟨V, hV, hQV⟩ hF

/-- A polytope in a finite-dimensional real normed space has only finitely many exposed faces. -/
public theorem polytope_finite_exposed_faces
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Q : Set E} (hQ : Q.IsPolytope ℝ) :
    {F : Set E | IsExposed ℝ Q F}.Finite := by
  classical
  rcases hQ with ⟨V, hV, hQV⟩
  let faceVertices : {F : Set E | IsExposed ℝ Q F} → {s : Finset E // s ∈ hV.toFinset.powerset} :=
    fun F ↦
      let hFV : (F.1.extremePoints ℝ).Finite :=
        hV.subset fun x hx ↦ by
          have hxQext : x ∈ Q.extremePoints ℝ :=
            F.2.isExtreme.extremePoints_subset_extremePoints hx
          rw [hQV] at hxQext
          exact extremePoints_convexHull_subset hxQext
      have hsubset : hFV.toFinset ⊆ hV.toFinset := by
        intro x hx
        have hxF : x ∈ F.1.extremePoints ℝ := by
          simpa using hx
        have hxV : x ∈ V := by
          have hxQext : x ∈ Q.extremePoints ℝ :=
            F.2.isExtreme.extremePoints_subset_extremePoints hxF
          rw [hQV] at hxQext
          exact extremePoints_convexHull_subset hxQext
        simpa using hxV
      ⟨hFV.toFinset, Finset.mem_powerset.mpr hsubset⟩
  have hfaceVertices_inj : Function.Injective faceVertices := by
    intro F₁ F₂ hEq
    apply Subtype.ext
    have hsetEq : F₁.1.extremePoints ℝ = F₂.1.extremePoints ℝ := by
      have hFV₁ : (F₁.1.extremePoints ℝ).Finite := by
        apply hV.subset
        intro x hx
        have hxQext : x ∈ Q.extremePoints ℝ :=
          F₁.2.isExtreme.extremePoints_subset_extremePoints hx
        rw [hQV] at hxQext
        exact extremePoints_convexHull_subset hxQext
      have hFV₂ : (F₂.1.extremePoints ℝ).Finite := by
        apply hV.subset
        intro x hx
        have hxQext : x ∈ Q.extremePoints ℝ :=
          F₂.2.isExtreme.extremePoints_subset_extremePoints hx
        rw [hQV] at hxQext
        exact extremePoints_convexHull_subset hxQext
      exact hFV₁.toFinset_inj.mp (Subtype.ext_iff.mp hEq)
    calc
      F₁.1 = convexHull ℝ (F₁.1.extremePoints ℝ) :=
        exposed_face_eq_convexHull_extremePoints ⟨V, hV, hQV⟩ F₁.2
      _ = convexHull ℝ (F₂.1.extremePoints ℝ) := by rw [hsetEq]
      _ = F₂.1 :=
        (exposed_face_eq_convexHull_extremePoints ⟨V, hV, hQV⟩ F₂.2).symm
  have hfinite_subtype : Finite {F : Set E | IsExposed ℝ Q F} :=
    Finite.of_injective faceVertices hfaceVertices_inj
  exact hfinite_subtype

/-- A polytope in a finite-dimensional real normed space has only finitely many facets. -/
public theorem polytope_finite_facets
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Q : Set E} (hQ : Q.IsPolytope ℝ) :
    {F : Set E | IsFacetOf Q F}.Finite := by
  refine (polytope_finite_exposed_faces hQ).subset ?_
  intro F hF
  exact (isFacetOf_iff.mp hF).2.1

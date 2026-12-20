/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron.MinkowskiWeyl
public import ReasLib.Analysis.Convex.MatrixPolyhedron.Recession
public import ReasLib.Analysis.Convex.FinitelyGeneratedCone

/-!
# Linear images and recession cones of polyhedra

A linear image of a real polyhedron is polyhedral. In a decomposition
as a polytope plus a finitely generated cone, the map sends the polytope
to a polytope and the cone generators to generators of the image cone.
For a nonempty polyhedron this cone is the recession cone, so taking
the recession cone commutes with the linear image.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli,
  *Integer Programming* (2014), Section 3.12.
-/

@[expose] public section

open scoped Pointwise BigOperators Matrix

section

variable {n : ℕ}

/-- a linear image of a polyhedron is again a polyhedron. -/
lemma linearImage_isPolyhedron_of_polyhedron
    {k : ℕ}
    (f : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (P : Set (Fin n → ℝ))
    (hP_polyhedron : is_polyhedron P) :
    is_polyhedron (f '' P) := by
  rcases (is_polyhedron_iff_eq_polytope_add_finitely_generated_cone).1 hP_polyhedron with
    ⟨Q, hQ_polytope, q, rays, hrepr⟩
  have hImage_polytope : (f '' Q).IsPolytope ℝ := by
    rcases hQ_polytope with ⟨V, hV_finite, hV_eq⟩
    refine ⟨f '' V, hV_finite.image f, ?_⟩
    rw [← LinearMap.image_convexHull, hV_eq]
  refine (is_polyhedron_iff_eq_polytope_add_finitely_generated_cone).2
    ⟨f '' Q, hImage_polytope, q, fun i ↦ f (rays i), ?_⟩
  calc
    f '' P = f '' (Q + Conic.finitelyGeneratedCone (R := ℝ) rays) := by rw [hrepr]
    _ = f '' Q + f '' Conic.finitelyGeneratedCone (R := ℝ) rays := Set.image_add f
    _ = f '' Q + Conic.finitelyGeneratedCone (R := ℝ) (fun i ↦ f (rays i)) := by
          rw [Conic.image_finitelyGeneratedCone]

/-- recession cones commute with linear images of nonempty
polyhedra. -/
lemma recessionCone_linearImage_eq_image_recessionCone_of_polyhedron
    {k : ℕ}
    (f : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (P : Set (Fin n → ℝ))
    (hP_polyhedron : is_polyhedron P)
    (hP_nonempty : P.Nonempty) :
    recessionCone ℝ (f '' P) = f '' recessionCone ℝ P := by
  rcases hP_polyhedron with ⟨m, A, b, rfl⟩
  rcases (is_polyhedron_iff_eq_polytope_add_finitely_generated_cone).1
      (show is_polyhedron (primal_feasible_region A b) from ⟨m, A, b, rfl⟩) with
    ⟨Q, hQ_polytope, q, rays, hrepr⟩
  rcases Set.IsPolytope.exists_fin_convexHull Q hQ_polytope with
    ⟨p, vertices, hQ_vertices⟩
  have hrepr_vertices :
      primal_feasible_region A b = convexHull ℝ (Set.range vertices) +
        Conic.finitelyGeneratedCone (R := ℝ) rays := by
    rwa [hQ_vertices] at hrepr
  have hrec_source : recessionCone ℝ (primal_feasible_region A b) = Conic.finitelyGeneratedCone (R := ℝ) rays :=
    polyhedron_recessionCone_eq_finitely_generated_cone A b vertices rays hP_nonempty
      hrepr_vertices
  have hImage_polytope : (f '' Q).IsPolytope ℝ := by
    rcases hQ_polytope with ⟨V, hV_finite, hV_eq⟩
    refine ⟨f '' V, hV_finite.image f, ?_⟩
    rw [← LinearMap.image_convexHull, hV_eq]
  have hImage_repr :
      f '' primal_feasible_region A b = f '' Q +
        Conic.finitelyGeneratedCone (R := ℝ) (fun i ↦ f (rays i)) := by
    calc
      f '' primal_feasible_region A b = f '' (Q + Conic.finitelyGeneratedCone (R := ℝ) rays) := by rw [hrepr]
      _ = f '' Q + f '' Conic.finitelyGeneratedCone (R := ℝ) rays := Set.image_add f
      _ = f '' Q + Conic.finitelyGeneratedCone (R := ℝ) (fun i ↦ f (rays i)) := by
            rw [Conic.image_finitelyGeneratedCone]
  have hImage_polyhedron : is_polyhedron (f '' primal_feasible_region A b) := by
    exact (is_polyhedron_iff_eq_polytope_add_finitely_generated_cone).2
      ⟨f '' Q, hImage_polytope, q, fun i ↦ f (rays i), hImage_repr⟩
  rcases hImage_polyhedron with ⟨m', A', b', hImage_matrix⟩
  have hImage_nonempty : (f '' primal_feasible_region A b).Nonempty := hP_nonempty.image f
  have hImage_repr_vertices :
      primal_feasible_region A' b' =
        convexHull ℝ (Set.range fun i ↦ f (vertices i)) +
          Conic.finitelyGeneratedCone (R := ℝ) (fun i ↦ f (rays i)) := by
    change primal_feasible_region A' b' = _
    rw [← hImage_matrix, hImage_repr, hQ_vertices, LinearMap.image_convexHull]
    congr 2
    ext z
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨vertices i, ⟨i, rfl⟩, rfl⟩
  have hrec_image :
      recessionCone ℝ (f '' primal_feasible_region A b) =
        Conic.finitelyGeneratedCone (R := ℝ) (fun i ↦ f (rays i)) := by
    rw [hImage_matrix]
    exact polyhedron_recessionCone_eq_finitely_generated_cone A' b'
      (fun i ↦ f (vertices i)) (fun i ↦ f (rays i))
      (by rwa [← hImage_matrix]) hImage_repr_vertices
  change recessionCone ℝ (f '' primal_feasible_region A b) = f '' recessionCone ℝ (primal_feasible_region A b)
  rw [hrec_image, hrec_source, Conic.image_finitelyGeneratedCone]

end

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Geometry.Euclidean.Projection
public import ReasLib.Analysis.InnerProductSpace.Chebyshev

/-!
# Metric projection onto closed affine subspaces

For a nonempty closed affine subspace of a real Hilbert space, the closest-point
projection agrees with orthogonal projection. A point `p` is the projection of
`x` exactly when `p` lies in the subspace and `x - p` is orthogonal to every
difference of two points in it. The projection preserves affine combinations
of two input points for every real parameter.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 3.
-/

universe u

open EuclideanGeometry
open scoped InnerProductSpace

namespace AffineSubspace

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- For a point `p ∈ C`, the residual `x - p` belongs to the orthogonal complement of the
direction of `C` exactly when it is orthogonal to every difference `y - z` with `y, z ∈ C`. -/
private lemma sub_mem_direction_orthogonal_iff {C : AffineSubspace ℝ 𝓗}
    {x p : 𝓗} (hp : p ∈ (C : Set 𝓗)) :
    x - p ∈ C.directionᗮ ↔
      ∀ y ∈ (C : Set 𝓗), ∀ z ∈ (C : Set 𝓗), ⟪y - z, x - p⟫_ℝ = 0 := by
  constructor
  · intro hx y hy z hz
    exact Submodule.inner_right_of_mem_orthogonal
      (by simpa [vsub_eq_sub] using C.vsub_mem_direction hy hz)
      hx
  · intro hx
    exact (C.direction.mem_orthogonal (x - p)).2 fun v hv ↦ by
      rcases (C.mem_direction_iff_eq_vsub_right hp v).mp hv with ⟨y, hy, rfl⟩
      simpa [vsub_eq_sub] using hx y hy p hp

variable [CompleteSpace 𝓗]
variable {C : AffineSubspace ℝ 𝓗}
variable (hC_nonempty : (C : Set 𝓗).Nonempty) (hC_closed : IsClosed (C : Set 𝓗))

/-- For a nonempty closed affine subspace `C` of a real Hilbert space, the Chebyshev projection
of `x` agrees with the ambient value of the affine orthogonal projection. -/
public theorem projectionPoint_eq_orthogonalProjection
    [Nonempty C] [C.direction.HasOrthogonalProjection] (x : 𝓗) :
    projectionPoint (C : Set 𝓗)
        (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed C.convex) x =
      (orthogonalProjection C x : 𝓗) := by
  symm
  apply eq_projectionPoint_of_isBestApproximation
  exact ⟨orthogonalProjection_mem x, dist_orthogonalProjection_eq_infDist C x⟩

/-- For a nonempty closed affine subspace `C` of a real Hilbert space, `p` is the metric projection
of `x` exactly when `p ∈ C` and `x - p` is orthogonal to every difference `y - z` with
`y, z ∈ C`. -/
public theorem eq_projectionPoint_iff_mem_and_inner_sub_eq_zero {x p : 𝓗} :
    p = projectionPoint (C : Set 𝓗)
          (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed C.convex) x ↔
      p ∈ (C : Set 𝓗) ∧
        ∀ y ∈ (C : Set 𝓗), ∀ z ∈ (C : Set 𝓗), ⟪y - z, x - p⟫_ℝ = 0 := by
  -- Local instance justification (proof-local temporary data): hC_nonempty supplies the subtype nonemptiness required by orthogonalProjection.
  letI : Nonempty C := nonempty_subtype.mpr hC_nonempty
  have hdir_closed : IsClosed (C.direction : Set 𝓗) :=
    (AffineSubspace.isClosed_direction_iff C).mpr hC_closed
  -- Local instance justification (proof-local temporary data): hC_closed yields the direction projection required by orthogonalProjection.
  letI : C.direction.HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ 𝓗 _ _ _ C.direction
      hdir_closed.completeSpace_coe
  rw [projectionPoint_eq_orthogonalProjection hC_nonempty hC_closed, eq_comm]
  rw [coe_orthogonalProjection_eq_iff_mem]
  exact and_congr_right fun hp ↦ by
    simpa only [vsub_eq_sub] using (sub_mem_direction_orthogonal_iff (x := x) hp)

/-- The metric projection onto a nonempty closed affine subspace of a real Hilbert space preserves
affine combinations of two points with any real coefficient `t`. -/
public theorem projectionPoint_lineMap (x₁ x₂ : 𝓗) (t : ℝ) :
    projectionPoint (C : Set 𝓗)
        (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed C.convex)
        ((1 - t) • x₁ + t • x₂) =
      (1 - t) • projectionPoint (C : Set 𝓗)
        (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed C.convex) x₁ +
      t • projectionPoint (C : Set 𝓗)
        (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed C.convex) x₂ := by
  -- Local instance justification (proof-local temporary data): hC_nonempty supplies the subtype nonemptiness required by orthogonalProjection.
  letI : Nonempty C := nonempty_subtype.mpr hC_nonempty
  have hdir_closed : IsClosed (C.direction : Set 𝓗) :=
    (AffineSubspace.isClosed_direction_iff C).mpr hC_closed
  -- Local instance justification (proof-local temporary data): hC_closed yields the direction projection required by orthogonalProjection.
  letI : C.direction.HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ 𝓗 _ _ _ C.direction
      hdir_closed.completeSpace_coe
  simp only [projectionPoint_eq_orthogonalProjection hC_nonempty hC_closed]
  have hline :=
    congrArg C.subtypeA ((orthogonalProjection C).apply_lineMap x₁ x₂ t)
  simpa only [C.subtypeA.apply_lineMap, AffineSubspace.coe_subtypeA,
    AffineMap.lineMap_apply_module] using hline

end AffineSubspace

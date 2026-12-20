/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.StdSimplex
public import ReasLib.Analysis.Convex.SupportFunction.CoordinatewiseMax
public import ReasLib.Optimization.Proximal.SupportFunction
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Proximal mapping of the coordinatewise maximum

The coordinatewise maximum is the support function of the standard simplex.
For a positive weight `λ`, project `x / λ` onto that simplex in Euclidean
coordinates and send each projection point `u` to `x - λ • u`. The
resulting set is the proximal mapping of the weighted maximum at `x`.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

public section

namespace EuclideanSpace

open scoped Pointwise

/-- For `lam > 0`, the proximal mapping of the scaled coordinatewise maximum at `x`
is the image under `u ↦ x - lam • u` of the projection set of `lam⁻¹ • x` onto the
standard simplex transported into Euclidean space. -/
theorem prox_max_eq_image_projection {n : ℕ} [Nonempty (Fin n)]
    (lam : ℝ) (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin n)) :
    prox[fun y : EuclideanSpace ℝ (Fin n) ↦ (lam : EReal) * (coordinatewiseMax y.ofLp : EReal)] x =
      Set.image (fun u ↦ x - lam • u) (P[WithLp.toLp 2 '' standardSimplex ℝ (Fin n)] (lam⁻¹ • x)) := by
  let Δ : Set (EuclideanSpace ℝ (Fin n)) := WithLp.toLp 2 '' standardSimplex ℝ (Fin n)
  let lamPos : PosReal := ⟨lam, hlam⟩
  have hNonempty : Δ.Nonempty := stdSimplex_nonempty (Fin n)
  have hClosed : IsClosed Δ := stdSimplex_isClosed (Fin n)
  have hConvex : Convex ℝ Δ := stdSimplex_convex (Fin n)
  have hprox_support :
      prox[fun y : EuclideanSpace ℝ (Fin n) ↦ (lam : EReal) * (coordinatewiseMax y.ofLp : EReal)] x =
        {x - lam • (metricProjectionOfComplete Δ hNonempty hClosed.isComplete hConvex
          (lam⁻¹ • x) : EuclideanSpace ℝ (Fin n))} := by
    -- Rewrite the penalty as a scaled support function and evaluate its proximal mapping.
    rw [smul_max_eq_support]
    simpa [lamPos] using
      prox_support_function_eq_singleton_sub_smul_metricProjection
        (C := Δ) (hC_nonempty := hNonempty) (hC_complete := hClosed.isComplete)
        (hC_convex := hConvex) lamPos x
  have hproj :
      P[Δ] (lam⁻¹ • x) =
        {(metricProjectionOfComplete Δ hNonempty hClosed.isComplete hConvex (lam⁻¹ • x) :
          EuclideanSpace ℝ (Fin n))} := by
    -- Rewrite the set-valued projection as the singleton of the metric projection.
    simpa [projectionPoint_eq_metricProjectionOfComplete
      (C := Δ) (hC_nonempty := hNonempty) (hC_complete := hClosed.isComplete)
      (hC_convex := hConvex) (hC_closed := hClosed) (lam⁻¹ • x)] using
        projection_mapping_eq_singleton_of_nonempty_closed_convex
          (C := Δ) (hC_nonempty := hNonempty) (hC_closed := hClosed) (hC_convex := hConvex)
          (lam⁻¹ • x)
  change _ = Set.image (fun u ↦ x - lam • u) (P[Δ] (lam⁻¹ • x))
  rw [hprox_support, hproj, Set.image_singleton]

end EuclideanSpace

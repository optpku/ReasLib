/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
public import ReasLib.Analysis.Convex.EuclideanSubdifferentialGradient
public import Mathlib.Analysis.Calculus.FDeriv.Norm

/-!
# Subdifferential of the Euclidean norm

The Euclidean norm has the closed unit ball as its subdifferential at
the origin. At a nonzero point it is differentiable, and its
subdifferential is the singleton containing the normalized point.
The same piecewise formula is available for the inner-product
representation of the subdifferential.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 3.
-/

@[expose] public section

noncomputable section

open InnerProductSpace (toDualMap)
open Metric
open scoped Gradient

variable {n : ℕ}

/-- Membership in the Euclidean subdifferential of the norm at the origin is equivalent to
the Euclidean norm bound `‖z‖ ≤ 1`. -/
lemma mem_euclideanSubdifferentialAt_l2_norm_zero_iff_norm_le_one
    {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ euclideanSubdifferentialAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) (0 : EuclideanSpace ℝ (Fin n)) ↔ ‖z‖ ≤ 1 := by
  rw [mem_euclideanSubdifferentialAt_iff]
  simpa [subdifferentialAt] using
    (mem_strongDualSubdifferential_norm_zero_iff (g := toDualMap ℝ (EuclideanSpace ℝ (Fin n)) z))

/-- Away from the origin, the Euclidean gradient of the norm is the normalized vector
`‖x‖⁻¹ • x`. -/
lemma gradient_l2_norm_eq_inv_smul {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x = ‖x‖⁻¹ • x := by
  have hdiff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x :=
    (contDiffAt_norm (𝕜 := ℝ) (n := 1) hx).differentiableAt one_ne_zero
  have hnormx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnormalized_norm : ‖‖x‖⁻¹ • x‖ = 1 := by
    calc
      ‖‖x‖⁻¹ • x‖ = |‖x‖⁻¹| * ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ = ‖x‖⁻¹ * ‖x‖ := by
        rw [abs_of_nonneg]
        exact inv_nonneg.mpr (norm_nonneg x)
      _ = 1 := by
        rw [inv_mul_cancel₀ hnormx]
  have hgrad_norm_le : ‖∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x‖ ≤ 1 := by
    calc
      ‖∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x‖ = ‖toDualMap ℝ (EuclideanSpace ℝ (Fin n)) (∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x)‖ := by
        exact ((toDualMap ℝ (EuclideanSpace ℝ (Fin n))).norm_map (∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x)).symm
      _ = ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x‖ := by
        congr 1
        ext y
        simpa [InnerProductSpace.toDual_apply_eq_toDualMap_apply] using
          (hdiff.hasGradientAt.fderiv_apply (y := y)).symm
      _ ≤ 1 := by
        exact
          (norm_fderiv_le_of_lipschitz ℝ
            (f := fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) (x₀ := x) lipschitzWith_one_norm)
  have hinner : inner ℝ (∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x) (‖x‖⁻¹ • x) = 1 := by
    calc
      inner ℝ (∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x) (‖x‖⁻¹ • x)
          = fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x (‖x‖⁻¹ • x) := by
              simpa using
                (inner_gradient_left (𝕜 := ℝ) (f := fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖)
                  (x := x) (y := ‖x‖⁻¹ • x) hdiff)
      _ = ‖x‖⁻¹ * fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x x := by
        rw [ContinuousLinearMap.map_smul]
        simp [smul_eq_mul]
      _ = ‖x‖⁻¹ * ‖x‖ := by
        rw [hdiff.fderiv_norm_self]
      _ = 1 := by
        rw [inv_mul_cancel₀ hnormx]
  have hgrad_norm_eq : ‖∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x‖ = 1 := by
    have hgrad_norm_ge : 1 ≤ ‖∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x‖ := by
      have hcs :
          inner ℝ (∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x) (‖x‖⁻¹ • x) ≤
            ‖∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x‖ * ‖‖x‖⁻¹ • x‖ := by
        simpa using real_inner_le_norm (∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x) (‖x‖⁻¹ • x)
      rw [hinner, hnormalized_norm, mul_one] at hcs
      exact hcs
    linarith
  exact (inner_eq_one_iff_of_norm_eq_one hgrad_norm_eq hnormalized_norm).mp hinner

/-- The Euclidean subdifferential of the norm is the closed unit ball at the origin and the
singleton containing the normalized vector away from the origin. -/
theorem euclidean_subdifferentialAt_l2_norm_eq_piecewise (x : EuclideanSpace ℝ (Fin n)) :
    euclideanSubdifferentialAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x =
      if x = 0 then
        closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
      else
        {‖x‖⁻¹ • x} := by
  by_cases hx : x = 0
  · subst x
    ext z
    simpa [Metric.mem_closedBall, dist_eq_norm] using
      (mem_euclideanSubdifferentialAt_l2_norm_zero_iff_norm_le_one (z := z))
  · have hdiff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x :=
      (contDiffAt_norm (𝕜 := ℝ) (n := 1) hx).differentiableAt one_ne_zero
    rw [ite_eq_right hx]
    simpa [gradient_l2_norm_eq_inv_smul hx] using
      (euclideanSubdifferentialAt_eq_singleton_gradient_of_differentiableAt
        (f := fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) convexOn_univ_norm hdiff)

/-- At the origin, the Euclidean norm subdifferential is the closed Euclidean unit ball. -/
@[simp] theorem euclidean_subdifferentialAt_l2_norm_zero_eq_closedBall :
    euclideanSubdifferentialAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) (0 : EuclideanSpace ℝ (Fin n)) = closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  simpa using euclidean_subdifferentialAt_l2_norm_eq_piecewise (0 : EuclideanSpace ℝ (Fin n))

/-- Away from the origin, the Euclidean norm subdifferential is the singleton containing the
normalized vector. -/
theorem euclidean_subdifferentialAt_l2_norm_eq_singleton_of_ne_zero
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    euclideanSubdifferentialAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x = {‖x‖⁻¹ • x} := by
  simpa [hx] using euclidean_subdifferentialAt_l2_norm_eq_piecewise x

/-- The inner-product subdifferential of the Euclidean norm has the same piecewise
characterization as the vector-side Euclidean subdifferential. -/
theorem innerProduct_subdifferentialAt_l2_norm_eq_piecewise (x : EuclideanSpace ℝ (Fin n)) :
    innerProductSubdifferentialAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x =
      if x = 0 then
        closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
      else
        {‖x‖⁻¹ • x} := by
  exact euclidean_subdifferentialAt_l2_norm_eq_piecewise x

end

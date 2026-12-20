/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.InnerProduct.Affine
public import ReasLib.Optimization.Proximal.CoordinateLinfty

/-!
# Subgradients of the supremum norm of an affine residual

The Euclidean subdifferential of `y ↦ ‖A y + b‖∞` is the transpose image of the
supremum-norm subdifferential at the residual. At zero residual this is the
image of the `ℓ₁` unit ball. At a nonzero residual it is the image of signed
simplex weights supported on the coordinates with maximal absolute value.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 3.
-/

public section

open WithLp (toLp ofLp)

namespace InnerProductAffine

variable {m n : ℕ}

/-- Pulling back the coordinate `ℓ∞` subdifferential along `y ↦ A y + b` gives the
transpose image of the `ℓ∞` subdifferential at the residual `A x + b`. -/
theorem linf_eq_transpose_image
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanSubdifferentialAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖ofLp (A.toEuclideanLin y + b)‖) x =
      A.transpose.toEuclideanLin ''
        euclideanSubdifferentialAt (fun y : EuclideanSpace ℝ (Fin m) ↦ ‖ofLp y‖) (A.toEuclideanLin x + b) := by
  let coordMap : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] Fin m → ℝ :=
    (WithLp.linearEquiv (p := (2 : ENNReal)) (K := ℝ) (V := Fin m → ℝ)).toLinearMap
  have hconv : ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin m) ↦ ‖coordMap y‖) := by
    simpa using! convexOn_univ_norm.comp_linearMap coordMap
  exact Euclidean.subdifferentialAt_affine_eq_transpose_image A b x (fun y ↦ ‖ofLp y‖)
    (by simpa [coordMap] using hconv)

/-- The subdifferential of the affine coordinate `ℓ∞` objective at `x` is the transpose
image of the `ℓ₁` unit ball when `A x + b = 0`. At a nonzero residual it is the transpose
image of the active-coordinate face with each coefficient multiplied by its residual sign. -/
theorem linf_eq_piecewise
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanSubdifferentialAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖ofLp (A.toEuclideanLin y + b)‖) x =
      if A.toEuclideanLin x + b = 0 then
        A.transpose.toEuclideanLin '' {z : EuclideanSpace ℝ (Fin m) | EuclideanSpace.l1Norm z ≤ 1}
      else
        A.transpose.toEuclideanLin ''
          ((fun coeff : Fin m → ℝ ↦
              toLp 2 fun i ↦ coeff i * Real.sign (ofLp (A.toEuclideanLin x + b) i)) ''
            activeCoordinateFace (fun i ↦ |ofLp (A.toEuclideanLin x + b) i|)) := by
  -- Rewrite once by the affine chain rule result, then specialize the residual-side formula.
  rw [linf_eq_transpose_image]
  by_cases h : A.toEuclideanLin x + b = 0
  · simp [h, euclidean_subdifferentialAt_linf_zero_eq_l1_unitBall]
  · simp [h,
      euclidean_subdifferentialAt_linf_eq_signed_activeCoordinateFace
        (A.toEuclideanLin x + b) h]

end InnerProductAffine

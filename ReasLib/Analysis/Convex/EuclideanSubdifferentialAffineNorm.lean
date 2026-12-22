/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.EuclideanSubdifferentialNorm
public import ReasLib.Analysis.Convex.Subdifferential.InnerProduct.Affine

/-!
# Subdifferential of an affine Euclidean norm

The subdifferential of `x ↦ ‖A x + b‖` is the transpose image of
the norm subdifferential at `A x + b`. This is the image of the
closed unit ball when the affine residual is zero. At a nonzero
residual it is the singleton given by applying the transpose to the
normalized residual. The transpose formula expresses pullback of
linear functionals under the Riesz identification.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 3.
-/

@[expose] public section

section

open Metric

variable {m n : ℕ}

/-- Pulling back the Euclidean norm subdifferential along the affine map `y ↦ A y + b` gives the
vector-form chain-rule description `Aᵀ ∂‖·‖(A x + b)`. -/
theorem Euclidean.subdifferentialAt_affine_norm_eq_transpose_image
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanSubdifferentialAt (fun y ↦ ‖A.toEuclideanLin y + b‖) x =
      A.transpose.toEuclideanLin ''
        euclideanSubdifferentialAt (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖z‖) (A.toEuclideanLin x + b) := by
  exact Euclidean.subdifferentialAt_affine_eq_transpose_image A b x
    (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖z‖) convexOn_univ_norm

-- Proof sketch: first rewrite the affine subdifferential through the transpose-image formula
-- above. Then specialize Proposition 3.15 at the residual vector `A.toEuclideanLin x + b`; the
-- zero case gives the transpose image of the closed unit ball, and the nonzero case gives the
-- transpose of the singleton containing the normalized residual.
/-- The Euclidean subdifferential of an affine norm is the transpose image of the residual norm subdifferential, with explicit zero and nonzero cases. -/
theorem euclidean_subdifferentialAt_affine_l2_norm_eq_piecewise
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanSubdifferentialAt (fun y ↦ ‖A.toEuclideanLin y + b‖) x =
      if A.toEuclideanLin x + b = 0 then
        A.transpose.toEuclideanLin '' closedBall (0 : EuclideanSpace ℝ (Fin m)) 1
      else
        {A.transpose.toEuclideanLin
          (‖A.toEuclideanLin x + b‖⁻¹ • (A.toEuclideanLin x + b))} := by
  -- Rewrite once by the affine chain rule result, then specialize the residual-side formula.
  rw [Euclidean.subdifferentialAt_affine_norm_eq_transpose_image]
  by_cases h : A.toEuclideanLin x + b = 0
  · simp [h, euclidean_subdifferentialAt_l2_norm_zero_eq_closedBall]
  · simp [h,
      euclidean_subdifferentialAt_l2_norm_eq_singleton_of_ne_zero
        (x := A.toEuclideanLin x + b) h]

/-- If the affine residual vanishes, the subdifferential is the transpose image of the closed unit ball. -/
@[simp] theorem euclidean_subdifferentialAt_affine_l2_norm_eq_image_closedBall_of_eq_zero
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (h : A.toEuclideanLin x + b = 0) :
    euclideanSubdifferentialAt (fun y ↦ ‖A.toEuclideanLin y + b‖) x =
      A.transpose.toEuclideanLin '' closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 := by
  simpa [h] using
    (euclidean_subdifferentialAt_affine_l2_norm_eq_piecewise A b x)

/-- For a nonzero affine residual, the subdifferential is the singleton containing its normalized transpose image. -/
theorem euclidean_subdifferentialAt_affine_l2_norm_eq_singleton_of_ne_zero
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (h : A.toEuclideanLin x + b ≠ 0) :
    euclideanSubdifferentialAt (fun y ↦ ‖A.toEuclideanLin y + b‖) x =
      {A.transpose.toEuclideanLin
        (‖A.toEuclideanLin x + b‖⁻¹ • (A.toEuclideanLin x + b))} := by
  simpa [h] using
    (euclidean_subdifferentialAt_affine_l2_norm_eq_piecewise A b x)

end

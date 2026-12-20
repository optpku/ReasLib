/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.Blur.Discrete
public import ReasLib.Analysis.InverseProblems.InfluenceMatrix
public import ReasLib.Optimization.Applications.Tikhonov

/-!
# Tikhonov residuals for discrete image deblurring

For a discrete point-spread function, the signed residual is the blurred
Tikhonov reconstruction minus the vectorized observed image. Composing the
blur matrix with the reconstruction operator gives the influence matrix.
Applying the influence matrix minus the identity to the data gives the same
residual, which can then be used in parameter-selection criteria.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 7.
-/

public section

noncomputable section

namespace Blur2D

/-- The signed Tikhonov residual family for a vectorized discrete image-deblurring
datum, as used in the minimum-bound method. -/
@[expose] def tikhonovResidual {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (dObs : Matrix (Fin n_x) (Fin n_y) ℝ) :
    ℝ → EuclideanSpace ℝ (Fin n_x × Fin n_y) :=
  let K := blurMatrix psf
  let d := vectorize dObs
  fun α ↦ K.toEuclideanLin (Tikhonov.reconstruction K α d) - d

/-- At parameter `α`, the discrete image-deblurring residual is the blurred
Tikhonov reconstruction minus the vectorized observed image. -/
@[simp] theorem tikhonovResidual_apply {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (dObs : Matrix (Fin n_x) (Fin n_y) ℝ) (α : ℝ) :
    tikhonovResidual psf dObs α =
      (blurMatrix psf).toEuclideanLin
          (Tikhonov.reconstruction (blurMatrix psf) α (vectorize dObs)) -
        vectorize dObs := rfl

/-- The influence matrix on the image grid is the blur matrix composed with the
Tikhonov reconstruction operator at parameter `α`. -/
@[expose] def tikhonovInfluence {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (α : ℝ) :
    Matrix (Fin n_x × Fin n_y) (Fin n_x × Fin n_y) ℝ :=
  influenceMatrix (blurMatrix psf)
    (Tikhonov.operator (blurMatrix psf) α)

/-- The regularized residual of the vectorized observed image computed from the
Tikhonov influence matrix equals the blurred reconstruction minus the vectorized image. -/
theorem regularizedResidual_tikhonovInfluence {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (dObs : Matrix (Fin n_x) (Fin n_y) ℝ)
    (α : ℝ) :
    regularizedResidual (tikhonovInfluence psf α) (vectorize dObs) =
      tikhonovResidual psf dObs α := by
  have hRecon :
      regularizedSolution
          (Tikhonov.operator (blurMatrix psf) α)
          (vectorize dObs) =
        Tikhonov.reconstruction (blurMatrix psf) α (vectorize dObs) := by
    rw [regularizedSolution_eq, Tikhonov.reconstruction_eq]
    rw [Tikhonov.operator_def]
  calc
    regularizedResidual (tikhonovInfluence psf α) (vectorize dObs) =
        (blurMatrix psf).toEuclideanLin
            (regularizedSolution
              (Tikhonov.operator (blurMatrix psf) α)
              (vectorize dObs)) -
          vectorize dObs := by
          rw [tikhonovInfluence]
          exact regularizedResidual_influenceMatrix
            (blurMatrix psf)
            (Tikhonov.operator (blurMatrix psf) α)
            (vectorize dObs)
    _ =
        (blurMatrix psf).toEuclideanLin
            (Tikhonov.reconstruction (blurMatrix psf) α (vectorize dObs)) -
          vectorize dObs := by rw [hRecon]
    _ = tikhonovResidual psf dObs α := by
          symm
          exact tikhonovResidual_apply psf dObs α

end Blur2D

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.Perturbation
public import ReasLib.Optimization.LeastSquares.NormalEquation

/-!
# Local matrix estimates for nonlinear least squares

A neighborhood Lipschitz bound on the residual Jacobian gives a fixed-base
max-entry bound for the difference in Gauss–Newton Gram matrices. A
neighborhood Lipschitz bound on the residual-weighted Hessian correction
likewise controls its difference from its value at the base point. The Gram
estimate extends to the inverse normal matrix when the Gram matrix is
positive definite throughout a ball about the base point.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 7.
-/

public section

open scoped Matrix.Norms.Elementwise

namespace LeastSquares

variable {m n : ℕ}

/-- Neighborhood Lipschitz control of the residual Jacobian gives a fixed-basepoint
max-entry estimate for its Gauss–Newton Gram matrix. -/
theorem localDifferenceEstimateAt_normalMatrix
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n))
    (hRegular : NeighborhoodLipschitzEstimateAt (residualJacobianMatrix r) xStar) :
    LocalDifferenceEstimateAt (gaussNewtonNormalMatrix r) xStar := by
  change LocalDifferenceEstimateAt
    (fun x ↦ (residualJacobianMatrix r x).transpose * residualJacobianMatrix r x) xStar
  exact Matrix.localDifferenceEstimateAt_gram hRegular.localDifferenceEstimateAt

/-- Neighborhood Lipschitz control of the residual-weighted correction matrix gives a
fixed-basepoint max-entry estimate for the same field. -/
theorem localDifferenceEstimateAt_correctionMatrix
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n))
    (hRegular : NeighborhoodLipschitzEstimateAt (leastSquaresCorrectionMatrix r) xStar) :
    LocalDifferenceEstimateAt (leastSquaresCorrectionMatrix r) xStar :=
  hRegular.localDifferenceEstimateAt

/-- A fixed-basepoint max-entry estimate for the Gauss–Newton normal matrix and its positive
definiteness on a ball give a fixed-basepoint estimate for the nonsingular inverse. -/
theorem localDifferenceEstimateAt_inv_normalMatrix
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n))
    (hRegular : LocalDifferenceEstimateAt (gaussNewtonNormalMatrix r) xStar)
    (hPosDef :
      ∃ δ : {δ : ℝ // 0 < δ},
        ∀ x : EuclideanSpace ℝ (Fin n),
          x ∈ Metric.ball xStar δ.1 →
            (gaussNewtonNormalMatrix r x).PosDef) :
    LocalDifferenceEstimateAt
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (gaussNewtonNormalMatrix r x)⁻¹) xStar :=
  Matrix.localDifferenceEstimateAt_inv hRegular hPosDef

end LeastSquares

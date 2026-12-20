/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import ReasLib.Analysis.Calculus.LeastSquares

/-!
# The Newton step for nonlinear least squares

For the half-squared residual norm, the gradient is `Jᵀ r` and the full
Hessian is `Jᵀ J` plus the residual-weighted sum of the component Hessians.
When the full Hessian is invertible, the Newton update subtracts its inverse
applied to the gradient from the current point.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 7.
-/

@[expose] public section

noncomputable section

open Matrix

namespace LeastSquares

variable {m n : ℕ}

/-- The nonlinear least-squares Newton step for a residual map `r` at `x` is
`x - G(x)⁻¹ g(x)` when the full Hessian matrix `G(x)` is invertible. Here
`g(x) = J(x)ᵀ r(x)` is the gradient of the half-squared residual objective, and
`G(x) = J(x)ᵀ J(x) + S(x)`, where `S(x)` is the residual-weighted sum of the coordinate
Hessian matrices. -/
def newtonStep
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    [Invertible (leastSquaresHessianMatrix r x)] : EuclideanSpace ℝ (Fin n) :=
  x - Matrix.toEuclideanLin (⅟ (leastSquaresHessianMatrix r x)) (leastSquaresGradient r x)

/-- With an invertible least-squares Hessian matrix at `x`, the Newton step subtracts its
inverse applied to the least-squares gradient from `x`. -/
theorem newtonStep_eq
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    [Invertible (leastSquaresHessianMatrix r x)] :
    newtonStep r x =
      x - Matrix.toEuclideanLin (⅟ (leastSquaresHessianMatrix r x)) (leastSquaresGradient r x) :=
  rfl

/-- When the full least-squares Hessian matrix `G(x) = J(x)ᵀ J(x) + S(x)` is invertible, the
Newton step is `x - G(x)⁻¹ J(x)ᵀ r(x)`, where `J(x)` is the residual Jacobian and `S(x)` is
the residual-weighted Hessian correction. -/
theorem newtonStep_eq_transposeJacobian
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    [Invertible (leastSquaresHessianMatrix r x)] :
    newtonStep r x =
      x -
        Matrix.toEuclideanLin
          (⅟ (leastSquaresHessianMatrix r x))
          (Matrix.toEuclideanLin
            ((residualJacobianMatrix r x)ᵀ)
            (r x)) := by
  rfl

end LeastSquares

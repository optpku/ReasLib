/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.LeastSquares.Derivatives
public import ReasLib.Optimization.Algorithms.Newton.MatrixStep
import Mathlib.Tactic.NormNum

/-!
# The Newton model for nonlinear least squares

For a twice continuously differentiable residual map at the base point, the
Newton model expands in the trial displacement. Its constant term is half the
squared residual norm, its linear coefficient is `Jᵀ r`, and its quadratic
coefficient matrix is `Jᵀ J + S`, where `S` is the residual-weighted sum of
the coordinate Hessians.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 7.
-/

public section

open Matrix
open scoped LeastSquares

namespace Newton

/-- For a residual map `r` that is `C²` at `xk`, the Newton quadratic model at
trial point `x` has constant term half the squared residual norm, linear term given
by `J(xk)ᵀ r(xk)`, and quadratic term given by `J(xk)ᵀ J(xk) + S(xk)`.
Here `S(xk)` is the residual-weighted sum of the coordinate Hessians. -/
theorem matrixQuadraticModel_nonlinearLeastSquaresObjective {m n : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xk x : EuclideanSpace ℝ (Fin n)) (hResidualC2 : ContDiffAt ℝ 2 r xk) :
    matrixQuadraticModel (nonlinearLeastSquaresObjective r) xk
        (ConvexAnalysis.hessian (nonlinearLeastSquaresObjective r)) (x - xk) =
      (1 / 2 : ℝ) *
          dotProduct (EuclideanSpace.equiv (Fin m) ℝ (r xk)) (EuclideanSpace.equiv (Fin m) ℝ (r xk)) +
        inner ℝ (((J[r](xk))ᵀ).toEuclideanLin (r xk)) (x - xk) +
        (1 / 2 : ℝ) * inner ℝ (x - xk)
          (((J[r](xk))ᵀ * J[r](xk) + S[r](xk)).toEuclideanLin (x - xk)) := by
  have hr : DifferentiableAt ℝ r xk := hResidualC2.differentiableAt (by norm_num)
  simp only [matrixQuadraticModel, gradient_nonlinearLeastSquaresObjective r xk hr,
    hessian_nonlinearLeastSquaresObjective r xk hResidualC2,
    nonlinearLeastSquaresObjective, leastSquaresGradient, leastSquaresHessianMatrix]

end Newton

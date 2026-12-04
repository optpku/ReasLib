module

public import ReasLib.Analysis.Calculus.LeastSquares.Derivatives
public import ReasLib.Optimization.Algorithms.Newton.MatrixStep
import Mathlib.Tactic.NormNum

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

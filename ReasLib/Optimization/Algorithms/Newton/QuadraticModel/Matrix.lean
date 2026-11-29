module

public import ReasLib.Analysis.Calculus.Gradient.Hessian.Matrix
public import ReasLib.Optimization.Algorithms.Newton.QuadraticModel

public section

open scoped Gradient

/-- On Euclidean space, the quadratic term of the second-order Taylor model uses the
standard-basis Hessian matrix acting on the displacement `y - x`. -/
theorem secondOrderTaylorModelAt_apply_hessianMatrix {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    secondOrderTaylorModelAt f x y =
      f x + inner ℝ (∇ f x) (y - x) +
        (1 / 2 : ℝ) * inner ℝ
          ((LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin n) ℝ)
            (hessian f x)).toEuclideanLin (y - x)) (y - x) := by
  have hmatrix :
      LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin n) ℝ) (hessian f x) =
        ConvexAnalysis.hessian f x := by
    rw [hessian_def]
    rfl
  rw [secondOrderTaylorModelAt_apply, hmatrix]
  have hlin : (ConvexAnalysis.hessian f x).toEuclideanLin (y - x) = hessian f x (y - x) :=
    congrArg
      (fun T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) ↦ T (y - x))
      (_root_.hessianMatrix_toEuclideanLin f x)
  rw [hlin]

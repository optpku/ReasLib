/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian.Matrix
public import ReasLib.Optimization.Algorithms.Newton.QuadraticModel

/-!
# Matrix form of the second-order Taylor model

In real Euclidean space, the second-order Taylor model at `x` can be evaluated
using the Hessian matrix in the standard orthonormal basis. Its quadratic
term at a trial point `y` is half the pairing of `y - x` with the Hessian
matrix acting on that displacement.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, 2nd ed. (2018), Chapter 1
-/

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

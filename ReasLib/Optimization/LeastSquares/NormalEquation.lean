/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import ReasLib.Analysis.Calculus.LeastSquares
public import ReasLib.Analysis.Matrix.PosDef

/-!
# Normal equations for nonlinear least squares

The Gauss–Newton step solves the normal equation with matrix `Jᵀ J` and
right-hand side `-Jᵀ r`. The Levenberg–Marquardt equation adds `μ I` to
the matrix, so positive damping yields a step given by the inverse
regularized matrix applied to the negative gradient.

The Gauss–Newton linear error coefficient is the product of the Euclidean
operator norms of the inverse Gram matrix and the residual-weighted Hessian
correction at the reference point. It vanishes when the residual is zero
there.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Sections 7.2 and 7.3.
-/

@[expose] public section

open Matrix

variable {m n : ℕ}

/-- For a Jacobian matrix `J`, right-hand side vector `g`, and damping parameter `μ`, a
Levenberg–Marquardt step `s` satisfies the regularized normal equation
`(Jᵀ * J + μ • 1).mulVec s = -g`. In nonlinear least squares the right-hand side vector is
`g = Jᵀ.mulVec r` for the residual vector `r`. -/
def solvesLevenbergMarquardtNormalEquation
    (J : Matrix (Fin m) (Fin n) ℝ) (g : Fin n → ℝ) (μ : ℝ) (s : Fin n → ℝ) : Prop :=
  (Jᵀ * J + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec s = -g

/-- A step satisfies the Levenberg–Marquardt normal equation if and only if multiplication by
the regularized Gram matrix sends the step to `-g`. -/
@[simp] theorem solvesLevenbergMarquardtNormalEquation_iff
    (J : Matrix (Fin m) (Fin n) ℝ) (g : Fin n → ℝ) (μ : ℝ) (s : Fin n → ℝ) :
    solvesLevenbergMarquardtNormalEquation J g μ s ↔
      (Jᵀ * J + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec s = -g :=
  Iff.rfl

/-- In the least-squares specialization `g = Jᵀ.mulVec r`, the Levenberg–Marquardt normal
equation sends the step to the negated transposed Jacobian applied to the residual vector `r`. -/
@[simp] theorem solvesLevenbergMarquardtNormalEquation_residual_iff
    (J : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (μ : ℝ) (s : Fin n → ℝ) :
    solvesLevenbergMarquardtNormalEquation J (Jᵀ.mulVec r) μ s ↔
      (Jᵀ * J + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec s = -(Jᵀ.mulVec r) :=
  Iff.rfl

namespace LevenbergMarquardt

/-- A solution of the Levenberg–Marquardt normal equation with positive damping is the negative
of the inverse regularized Gram matrix applied to the gradient. -/
theorem step_eq_neg_inv_mulVec_of_solves
    (J : Matrix (Fin m) (Fin n) ℝ) (g step : EuclideanSpace ℝ (Fin n))
    {μ : ℝ} (hμ : 0 < μ) (hstep : solvesLevenbergMarquardtNormalEquation J g μ step) :
    step = -((Jᵀ * J + μ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).mulVec g := by
  let A := Jᵀ * J + μ • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hA : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp
      (Matrix.posDef_transpose_mul_self_add_smul_one J μ hμ).isUnit
  have hsolve : A.mulVec step = -g := hstep
  have hinv : A⁻¹.mulVec (-g) = step := by
    rw [← hsolve, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]
  simpa [A, Matrix.mulVec_neg] using hinv.symm

end LevenbergMarquardt


noncomputable section

open scoped LeastSquares Matrix.Norms.L2Operator

/-- The Gauss–Newton normal matrix at `x` is the Gram matrix of the Jacobian of the residual
map `r` at `x`. -/
def gaussNewtonNormalMatrix
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (J[r](x))ᵀ * J[r](x)

/-- The Gauss–Newton normal matrix is the product of the transposed residual Jacobian and the
residual Jacobian at the same point. -/
theorem gaussNewtonNormalMatrix_eq
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    gaussNewtonNormalMatrix r x = (J[r](x))ᵀ * J[r](x) :=
  rfl

/-- The points `xk` and `xNext` satisfy the Gauss–Newton normal equation when the Jacobian
Gram matrix at `xk` sends the increment `xNext - xk` to the negative least-squares
gradient `-J(xk)ᵀ r(xk)`. -/
def solvesGaussNewtonNormalEquation
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xk xNext : EuclideanSpace ℝ (Fin n)) : Prop :=
  (gaussNewtonNormalMatrix r xk).toEuclideanLin (xNext - xk) =
    -g[r](xk)

/-- The Gauss–Newton step condition is equivalent to the Euclidean matrix action of the
normal matrix at `xk` on `xNext - xk` equaling the negative least-squares gradient at `xk`. -/
theorem solvesGaussNewtonNormalEquation_iff
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xk xNext : EuclideanSpace ℝ (Fin n)) :
    solvesGaussNewtonNormalEquation r xk xNext ↔
      (gaussNewtonNormalMatrix r xk).toEuclideanLin (xNext - xk) = -g[r](xk) :=
  Iff.rfl

/-- In coordinates, the Gauss–Newton normal equation sends the increment from `xk` to
`xNext` to the negative least-squares gradient at `xk` by matrix-vector multiplication. -/
theorem solvesGaussNewtonNormalEquation_iff_mulVec
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xk xNext : EuclideanSpace ℝ (Fin n)) :
    solvesGaussNewtonNormalEquation r xk xNext ↔
      (gaussNewtonNormalMatrix r xk).mulVec (xNext - xk).ofLp =
        -(leastSquaresGradient r xk).ofLp := by
  rw [solvesGaussNewtonNormalEquation_iff]
  constructor
  · intro h
    simpa only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, WithLp.ofLp_neg] using
      congrArg WithLp.ofLp h
  · intro h
    apply WithLp.ofLp_injective 2
    simpa only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, WithLp.ofLp_neg] using h

/-- The linear coefficient in the one-step Gauss–Newton error estimate is
`‖(J(xStar)ᵀ J(xStar))⁻¹‖ * ‖S(xStar)‖`, where both matrix norms are Euclidean
(`ℓ₂`) operator norms. -/
def gaussNewtonLinearErrorCoefficient
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖(gaussNewtonNormalMatrix r xStar)⁻¹‖ * ‖S[r](xStar)‖

/-- The Gauss–Newton linear error coefficient is the product of the Euclidean operator norms
of the total inverse of the normal matrix and the residual-weighted correction matrix
at `xStar`. -/
theorem gaussNewtonLinearErrorCoefficient_eq
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    gaussNewtonLinearErrorCoefficient r xStar =
      ‖(gaussNewtonNormalMatrix r xStar)⁻¹‖ * ‖S[r](xStar)‖ :=
  rfl

/-- If the residual vanishes at `xStar`, the linear coefficient in the one-step
Gauss–Newton error estimate is zero. -/
theorem gaussNewtonLinearErrorCoefficient_eq_zero_of_residual_eq_zero
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n)) (hResidualZero : r xStar = 0) :
    gaussNewtonLinearErrorCoefficient r xStar = 0 := by
  rw [gaussNewtonLinearErrorCoefficient_eq]
  simp [leastSquaresCorrectionMatrix_eq_zero_of_residual_eq_zero, hResidualZero]

end

end

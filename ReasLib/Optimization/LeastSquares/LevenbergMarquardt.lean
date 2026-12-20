/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import ReasLib.Analysis.Matrix.RegularizedGram
public import ReasLib.LinearAlgebra.Matrix.PosDef.Diagonal

/-!
# Scaled Levenberg–Marquardt steps

The scaled Levenberg–Marquardt step solves a normal equation with the
regularized matrix `Jᵀ J + μ D`, where `D` is positive definite and diagonal.
The coordinate sup norm of the scaled step `D s` is bounded by the trust-region
radius and reaches the boundary when the damping is positive. The iteration
accepts the trial point if its residual norm is no larger than the current
one, and otherwise keeps the current point.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 7.
-/

@[expose] public section

open Matrix

noncomputable section

variable {m n : ℕ} in
/-- The scaled Levenberg–Marquardt direction at `x` is the negative Euclidean action on
`r x` of the inverse of `(J x)ᵀ * J x + μ • D x` multiplied by `(J x)ᵀ`. -/
def scaledLevenbergMarquardtDirection
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (D : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -((((Matrix.regularizedNormal (J x) (D x) μ)⁻¹) * (J x)ᵀ) :
      Matrix (Fin n) (Fin m) ℝ).toEuclideanLin
      (r x)

namespace LevenbergMarquardt

/-- The scaled direction applies the inverse regularized normal matrix times the transposed
Jacobian to the residual and negates the resulting vector. -/
theorem scaledDirection_eq {m n : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (D : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    scaledLevenbergMarquardtDirection J r D μ x =
      -((((Matrix.regularizedNormal (J x) (D x) μ)⁻¹) * (J x)ᵀ) :
          Matrix (Fin n) (Fin m) ℝ).toEuclideanLin
          (r x) := rfl

variable {m n : ℕ}

/-- A trial step is accepted exactly when the residual norm at the trial point is at most
the residual norm at the current point. -/
def stepAccepted
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (xk step : EuclideanSpace ℝ (Fin n)) : Prop :=
  ‖r (xk + step)‖ ≤ ‖r xk‖

/-- The acceptance test compares the Euclidean residual norms at the trial and current points. -/
theorem stepAccepted_iff
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (xk step : EuclideanSpace ℝ (Fin n)) :
    stepAccepted r xk step ↔ ‖r (xk + step)‖ ≤ ‖r xk‖ :=
  Iff.rfl

/-- A scaled Levenberg–Marquardt iteration at `x_k` with trust-region radius
`Δ_k > 0` and positive definite diagonal scaling matrix `D_k` consists of a parameter `μ_k ≥ 0`,
a step `s_k`, the accepted or rejected next iterate `x_{k+1}`, a positive next trust-region
radius `Δ_{k+1} > 0`, and a next positive definite diagonal scaling matrix `D_{k+1}` such that
the step solves the damped normal equation
`(J(x_k)ᵀ * J(x_k) + μ_k • D_k) s_k = -J(x_k)ᵀ r(x_k)`. The coordinate sup norm of
`D_k s_k` is at most `Δ_k` when `μ_k = 0` and equals `Δ_k` when `μ_k > 0`. The next
point is the trial point if its Euclidean residual norm is at most the current one,
and is the current point otherwise. -/
structure Iteration
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) (Δk : ℝ) (Dk : Matrix (Fin n) (Fin n) ℝ) where
  mu : ℝ
  step : EuclideanSpace ℝ (Fin n)
  /-- The next point after accepting or rejecting the trial step. -/
  xNext : EuclideanSpace ℝ (Fin n)
  deltaNext : ℝ
  scalingMatrixNext : Matrix (Fin n) (Fin n) ℝ
  delta_pos : 0 < Δk
  scalingMatrix_posDef : IsPositiveDefiniteDiagonalMatrix Dk
  mu_nonneg : 0 ≤ mu
  regularizedNormalEquation :
    (Matrix.regularizedNormal (J xk) Dk mu).mulVec step.ofLp =
      -((J xk)ᵀ.mulVec (r xk).ofLp)
  trustRegionCase :
    if mu = 0 then ‖Dk.mulVec step.ofLp‖ ≤ Δk else ‖Dk.mulVec step.ofLp‖ = Δk
  deltaNext_pos : 0 < deltaNext
  scalingMatrixNext_posDef : IsPositiveDefiniteDiagonalMatrix scalingMatrixNext
  acceptedUpdate :
    stepAccepted r xk step → xNext = xk + step
  rejectedUpdate :
    ¬ stepAccepted r xk step → xNext = xk

namespace Iteration

variable {m n : ℕ}
variable {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
variable {xk : EuclideanSpace ℝ (Fin n)} {Δk : ℝ} {Dk : Matrix (Fin n) (Fin n) ℝ}

/-- The trial point has Euclidean residual norm at most that of the current point. -/
def Accepted (iter : Iteration r J xk Δk Dk) : Prop :=
  stepAccepted r xk iter.step

/-- The trial point has strictly larger Euclidean residual norm than the current point. -/
def Rejected (iter : Iteration r J xk Δk Dk) : Prop :=
  ¬ iter.Accepted

/-- The Jacobian matrix used for the next iteration is obtained by evaluating `J` at `x_{k+1}`. -/
def nextJacobian
    (iter : Iteration r J xk Δk Dk) : Matrix (Fin m) (Fin n) ℝ :=
  J iter.xNext

/-- The current scaling matrix `D_k` is diagonal with strictly positive entries. -/
theorem currentScalingMatrix_posDef
    (iter : Iteration r J xk Δk Dk) :
    IsPositiveDefiniteDiagonalMatrix Dk :=
  iter.scalingMatrix_posDef

/-- The next scaling matrix `D_(k + 1)` is diagonal with strictly positive entries. -/
theorem nextScalingMatrix_posDef
    (iter : Iteration r J xk Δk Dk) :
    IsPositiveDefiniteDiagonalMatrix iter.scalingMatrixNext :=
  iter.scalingMatrixNext_posDef

/-- Acceptance is equivalent to the Euclidean residual norm being at most its current value. -/
theorem accepted_iff (iter : Iteration r J xk Δk Dk) :
    iter.Accepted ↔ ‖r (xk + iter.step)‖ ≤ ‖r xk‖ :=
  Iff.rfl

/-- Rejection is equivalent to failure of the nonincrease test for the Euclidean residual norm. -/
theorem rejected_iff (iter : Iteration r J xk Δk Dk) :
    iter.Rejected ↔ ¬ ‖r (xk + iter.step)‖ ≤ ‖r xk‖ :=
  Iff.rfl

/-- With zero damping, the coordinate sup norm of the scaled step is at most the radius. -/
theorem scaledStepNorm_le_of_mu_eq_zero
    (iter : Iteration r J xk Δk Dk) (hmu : iter.mu = 0) :
    ‖Dk.mulVec iter.step.ofLp‖ ≤ Δk := by
  simpa [hmu] using iter.trustRegionCase

/-- With nonzero damping, the coordinate sup norm of the scaled step equals the radius. -/
theorem scaledStepNorm_eq_of_mu_ne_zero
    (iter : Iteration r J xk Δk Dk) (hmu : iter.mu ≠ 0) :
    ‖Dk.mulVec iter.step.ofLp‖ = Δk := by
  have hmu_ne_zero : iter.mu ≠ 0 := hmu
  simpa [ite_eq_right hmu_ne_zero] using iter.trustRegionCase

/-- If the trial residual norm is at most the current one, the next point is the trial point. -/
theorem xNext_eq_of_accepted
    (iter : Iteration r J xk Δk Dk)
    (haccept : iter.Accepted) :
    iter.xNext = xk + iter.step :=
  iter.acceptedUpdate haccept

/-- If the trial residual norm is strictly larger, the next point is the current point. -/
theorem xNext_eq_of_rejected
    (iter : Iteration r J xk Δk Dk)
    (hreject : iter.Rejected) :
    iter.xNext = xk :=
  iter.rejectedUpdate hreject

/-- If the trial residual norm is at most the current one, the next Jacobian is `J (x_k + s_k)`. -/
theorem nextJacobian_eq_of_accepted
    (iter : Iteration r J xk Δk Dk)
    (haccept : iter.Accepted) :
    iter.nextJacobian = J (xk + iter.step) :=
  congrArg J (xNext_eq_of_accepted iter haccept)

/-- If the trial residual norm is strictly larger, the next Jacobian is `J x_k`. -/
theorem nextJacobian_eq_of_rejected
    (iter : Iteration r J xk Δk Dk)
    (hreject : iter.Rejected) :
    iter.nextJacobian = J xk :=
  congrArg J (xNext_eq_of_rejected iter hreject)

end Iteration

end LevenbergMarquardt

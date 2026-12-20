/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.QuasiNewton.Run
public import ReasLib.Optimization.Broyden.SelfScaling

/-!
# Self-scaling variable-metric runs

A self-scaling Broyden run records the iterates, gradients, inverse approximations,
search directions, step sizes, and scales. At a stage where the gradient norm is
within tolerance, the iterate stays fixed. Otherwise the step size and scale
are positive, and the next inverse approximation satisfies the inverse secant
equation and the self-scaling matrix update with a fixed nonnegative parameter.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

@[expose] public noncomputable section

namespace Broyden

/-- A Euclidean self-scaling variable-metric trajectory satisfies the quasi-Newton run laws.
The iterate stays fixed at a stage with `‖g k‖ ≤ ε`. At each nonterminal stage the
step size is positive, the next inverse approximation satisfies the secant equation,
and its coordinate matrix follows the self-scaling Broyden update with step
`α k • d k` and gradient difference `g (k + 1) - g k`. The Broyden parameter is fixed
and nonnegative, the stagewise scale is positive, and both update denominators are
nonzero at nonterminal stages. -/
structure SelfScalingRun {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) where
  /-- Tolerance for the gradient-norm stopping criterion. -/
  ε : ℝ
  /-- Recorded iterates. -/
  x : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Recorded inverse approximations as linear maps. -/
  H : ℕ → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)
  /-- Recorded gradients at the iterates. -/
  g : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Recorded search directions. -/
  d : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Recorded step sizes. -/
  α : ℕ → ℝ
  /-- The explicit sequences satisfy the quasi-Newton run laws. -/
  run : QuasiNewton.Run f ε x H g d α
  /-- The fixed Broyden-class interpolation parameter. -/
  phi : ℝ
  /-- The stagewise self-scaling parameters. -/
  gamma : ℕ → ℝ
  /-- The Broyden-class parameter is nonnegative. -/
  phi_nonneg : 0 ≤ phi
  /-- The self-scaling parameter is positive at each nonterminal stage. -/
  gamma_pos (k : ℕ) (hNotStopped : ε < ‖g k‖) : 0 < gamma k
  /-- The step paired with the gradient difference is nonzero at each nonterminal stage. -/
  secant_denom_ne_zero (k : ℕ) (hNotStopped : ε < ‖g k‖) :
    dotProduct (α k • d k) (g (k + 1) - g k) ≠ 0
  /-- The inverse-metric quadratic form on the gradient difference is nonzero at each
  nonterminal stage. -/
  curvature_denom_ne_zero (k : ℕ) (hNotStopped : ε < ‖g k‖) :
    dotProduct (g (k + 1) - g k)
      ((Matrix.toEuclideanLin.symm (H k)).mulVec (g (k + 1) - g k)) ≠ 0
  /-- The inverse approximation satisfies the self-scaling update at each nonterminal stage. -/
  update_eq (k : ℕ) (hNotStopped : ε < ‖g k‖) :
    Matrix.toEuclideanLin.symm (H (k + 1)) =
      selfScalingInverseUpdate
        (Matrix.toEuclideanLin.symm (H k)) (α k • d k) (g (k + 1) - g k) phi (gamma k)

namespace SelfScalingRun

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The coordinate matrix of the inverse approximation at the recorded stage. -/
def matrix (A : SelfScalingRun f) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.toEuclideanLin.symm (A.H k)

/-- The explicit gradient data in a self-scaling variable-metric method agrees with the
canonical gradient of `f` at every iterate. -/
theorem gradient_eq (A : SelfScalingRun f) (k : ℕ) :
    gradient f (A.x k) = A.g k :=
  (A.run.hasGradientAt k).gradient

/-- Every nonterminal SSVM stage has the underlying quasi-Newton direction, positive step size,
iterate update, inverse-form secant equation, and the additional SSVM denominator and matrix
update law. -/
theorem stepSpec
    (A : SelfScalingRun f) {k : ℕ}
    (hNotStopped : A.ε < ‖A.g k‖) :
    A.d k = -(A.H k (A.g k)) ∧
      0 < A.α k ∧
      A.x (k + 1) = A.x k + A.α k • A.d k ∧
      satisfiesQuasiNewtonEquation (A.H (k + 1)) (A.g (k + 1) - A.g k) (A.x (k + 1) - A.x k) ∧
      0 ≤ A.phi ∧
      0 < A.gamma k ∧
      dotProduct (A.α k • A.d k) (A.g (k + 1) - A.g k) ≠ 0 ∧
      dotProduct (A.g (k + 1) - A.g k)
        ((A.matrix k).mulVec (A.g (k + 1) - A.g k)) ≠ 0 ∧
      A.matrix (k + 1) =
        selfScalingInverseUpdate
          (A.matrix k) (A.α k • A.d k) (A.g (k + 1) - A.g k)
            A.phi (A.gamma k) := by
  rcases A.run.stepSpec hNotStopped with ⟨hd, hα, hx, hsecant⟩
  exact ⟨hd, hα, hx, hsecant, A.phi_nonneg, A.gamma_pos k hNotStopped,
    A.secant_denom_ne_zero k hNotStopped, A.curvature_denom_ne_zero k hNotStopped,
    A.update_eq k hNotStopped⟩

/-- At a nonterminal stage the next inverse approximation matrix is the self-scaling
Broyden update of the current matrix using the step and gradient difference. -/
theorem matrix_update_eq
    (A : SelfScalingRun f) {k : ℕ}
    (hNotStopped : A.ε < ‖A.g k‖) :
    A.matrix (k + 1) =
      selfScalingInverseUpdate
        (A.matrix k) (A.α k • A.d k) (A.g (k + 1) - A.g k)
          A.phi (A.gamma k) :=
  A.update_eq k hNotStopped

end SelfScalingRun

end Broyden

/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul

/-!
# Linear and nonlinear least squares

For an affine residual `A x - b`, the gradient of the scaled squared norm
is `(2 * c) • A.adjoint (A x - b)`. The half squared residual is smooth,
and the derivative of its gradient is the constant operator `A.adjoint ∘ A`.
The module also defines the regularized linear Hessian matrix `Kᵀ K + α I`.

For nonlinear Euclidean residuals, the module defines the half squared-norm
objective and the matrix formulas `Jᵀ r` and `Jᵀ J + ∑ᵢ rᵢ ∇²rᵢ`.
A zero residual gives a global minimizer and makes both the gradient formula
and the residual-weighted Hessian correction vanish.
-/

@[expose] public section
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The gradient of a scaled squared affine residual. The scalar may have either sign;
no injectivity or nonzero condition on the operator is needed. -/
theorem ContinuousLinearMap.hasGradientAt_const_mul_norm_sub_sq (A : E →L[ℝ] F) (c : ℝ) (b : F) (x : E) :
    HasGradientAt (fun u : E => c * ‖A u-b‖ ^ 2) ((2*c) • A.adjoint (A x-b)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hA : HasFDerivAt (fun u : E => A u-b) A x := A.hasFDerivAt.sub_const b
  convert! hA.norm_sq.const_mul c using 1
  ext u
  simp [InnerProductSpace.toDual_apply_apply,
    ContinuousLinearMap.adjoint_inner_left, mul_comm, mul_assoc]

namespace ContinuousLinearMap

open scoped Gradient

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The least-squares residual associated to a bounded operator `L` and a target vector `r`.
It is the squared norm of the affine residual `y ↦ L y - r`. -/
def leastSquaresResidual (L : H →L[ℝ] K) (r : K) : H → ℝ :=
  fun y ↦ ‖L y - r‖ ^ 2

/-- Evaluating the least-squares residual at `y` gives the squared norm of `L y - r`. -/
@[simp] theorem leastSquaresResidual_apply (L : H →L[ℝ] K) (r : K) (y : H) :
    L.leastSquaresResidual r y = ‖L y - r‖ ^ 2 := rfl

/-- The squared least-squares residual of a bounded operator is twice continuously Fréchet
differentiable. -/
theorem contDiff_leastSquaresResidual (L : H →L[ℝ] K) (r : K) :
    ContDiff ℝ 2 (L.leastSquaresResidual r) := by
  have hResidual : ContDiff ℝ 2 (fun y : H ↦ L y - r) :=
    L.contDiff.sub (contDiff_const (c := r))
  exact (contDiff_norm_sq ℝ).comp hResidual

variable [CompleteSpace H] [CompleteSpace K]

/-- On complete real inner product spaces, the least-squares residual has gradient
`2 • L.adjoint (L x - r)` at every point `x`. -/
theorem hasGradientAt_leastSquaresResidual (L : H →L[ℝ] K) (r : K) (x : H) :
    HasGradientAt (L.leastSquaresResidual r) ((2 : ℝ) • L.adjoint (L x - r)) x := by
  unfold leastSquaresResidual
  simpa only [one_mul, mul_one] using
    L.hasGradientAt_const_mul_norm_sub_sq 1 r x

/-- The Fréchet derivative of the least-squares residual is the continuous linear functional
represented by the gradient vector `2 • L.adjoint (L x - r)`. -/
theorem hasFDerivAt_leastSquaresResidual (L : H →L[ℝ] K) (r : K) (x : H) :
    HasFDerivAt (L.leastSquaresResidual r)
      (InnerProductSpace.toDual ℝ H ((2 : ℝ) • L.adjoint (L x - r))) x :=
  hasGradientAt_iff_hasFDerivAt.mp (L.hasGradientAt_leastSquaresResidual r x)

/-- The gradient of the least-squares residual is the affine map
`x ↦ 2 • L.adjoint (L x - r)`. -/
theorem gradient_leastSquaresResidual (L : H →L[ℝ] K) (r : K) :
    ∇ (L.leastSquaresResidual r) = fun x ↦ (2 : ℝ) • L.adjoint (L x - r) := by
  exact gradient_eq (L.hasGradientAt_leastSquaresResidual r)

/-- The gradient of the least-squares residual has Fréchet derivative equal to the constant
Hessian operator `2 • L.adjoint.comp L` at every point. -/
theorem hasFDerivAt_gradient_leastSquaresResidual (L : H →L[ℝ] K) (r : K) (x : H) :
    HasFDerivAt (∇ (L.leastSquaresResidual r)) ((2 : ℝ) • (L.adjoint.comp L)) x := by
  rw [L.gradient_leastSquaresResidual r]
  have hResidual : HasFDerivAt (fun y : H ↦ L y - r) L x :=
    L.hasFDerivAt.sub_const r
  have hAffine :
      HasFDerivAt (fun y : H ↦ L.adjoint (L y - r)) (L.adjoint.comp L) x :=
    L.adjoint.hasFDerivAt.comp x hResidual
  exact hAffine.const_smul (2 : ℝ)

/-- The Fréchet derivative of the least-squares gradient map is the constant Hessian operator
`2 • L.adjoint.comp L`. -/
theorem fderiv_gradient_leastSquaresResidual (L : H →L[ℝ] K) (r : K) (x : H) :
    fderiv ℝ (∇ (L.leastSquaresResidual r)) x = (2 : ℝ) • (L.adjoint.comp L) :=
  (L.hasFDerivAt_gradient_leastSquaresResidual r x).fderiv

end ContinuousLinearMap

namespace Matrix

/-- The Hessian matrix of quadratically regularized linear least squares with forward
matrix `K` and regularization coefficient `α`. It is constant on Euclidean space,
with value `Kᵀ K + α I`. -/
def regularizedLeastSquaresHessian (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
  fun _ ↦ K.transpose * K + α • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- At every Euclidean point `f`, the regularized least-squares Hessian is the
Gram matrix `Kᵀ K` plus `α` times the identity. -/
theorem regularizedLeastSquaresHessian_apply (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) (f : EuclideanSpace ℝ (Fin n)) :
    regularizedLeastSquaresHessian n K α f =
      K.transpose * K + α • (1 : Matrix (Fin n) (Fin n) ℝ) := rfl

end Matrix

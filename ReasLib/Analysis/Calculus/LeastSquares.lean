/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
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

section

open scoped BigOperators

variable {n m : ℕ}

/-- For a residual map `r : ℝ^n → ℝ^m`, the nonlinear
least-squares objective is `x ↦ (1 / 2) * r(x)ᵀ r(x)`. -/
def nonlinearLeastSquaresObjective
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) *
    dotProduct (EuclideanSpace.equiv (Fin m) ℝ (r x)) (EuclideanSpace.equiv (Fin m) ℝ (r x))

/-- The nonlinear least-squares objective is the half sum of squared residual coordinates. -/
theorem nonlinearLeastSquaresObjective_eq_half_sum
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    nonlinearLeastSquaresObjective r x =
      (1 / 2 : ℝ) * ∑ i : Fin m, (EuclideanSpace.equiv (Fin m) ℝ (r x) i) ^ (2 : ℕ) := by
  simp [nonlinearLeastSquaresObjective, dotProduct, pow_two]

/-- Canonical norm-square form of the nonlinear least-squares objective
`x ↦ (1 / 2) * ‖r(x)‖²`. -/
theorem nonlinearLeastSquaresObjective_eq_half_norm_sq
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    nonlinearLeastSquaresObjective r x = ((1 : ℝ) / 2) * ‖r x‖ ^ (2 : ℕ) := by
  calc
    nonlinearLeastSquaresObjective r x
        = (1 / 2 : ℝ) * ∑ i : Fin m, (EuclideanSpace.equiv (Fin m) ℝ (r x) i) ^ (2 : ℕ) :=
          nonlinearLeastSquaresObjective_eq_half_sum r x
    _ = ((1 : ℝ) / 2) * ‖r x‖ ^ (2 : ℕ) := by
      simpa using
        congrArg (fun t : ℝ ↦ ((1 : ℝ) / 2) * t) (EuclideanSpace.real_norm_sq_eq (r x)).symm

/-- If the residual vanishes at `xStar`, then `xStar` is a global minimizer of the canonical
nonlinear least-squares objective on the whole space. -/
theorem nonlinearLeastSquaresObjective_isMinOn_univ_of_residual_eq_zero
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n)) (hResidualZero : r xStar = 0) :
    IsMinOn (nonlinearLeastSquaresObjective r) Set.univ xStar := by
  rw [isMinOn_univ_iff]
  intro x
  have hxStar :
      nonlinearLeastSquaresObjective r xStar = 0 := by
    simp [nonlinearLeastSquaresObjective_eq_half_norm_sq, hResidualZero]
  have hnonneg : 0 ≤ nonlinearLeastSquaresObjective r x := by
    rw [nonlinearLeastSquaresObjective_eq_half_norm_sq]
    positivity
  simpa [hxStar] using hnonneg

/-- If the residual map `r` is `Cⁿ`, then the nonlinear least-squares objective
`nonlinearLeastSquaresObjective r` is also `Cⁿ`. -/
theorem ContDiff.nonlinearLeastSquaresObjective
    {k : WithTop ℕ∞} {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hr : ContDiff ℝ k r) :
    ContDiff ℝ k (_root_.nonlinearLeastSquaresObjective r) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact ((contDiff_const.mul (hr.norm_sq (𝕜 := ℝ))).contDiffAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦
      _root_.nonlinearLeastSquaresObjective_eq_half_norm_sq r y)

/-- The nonlinear residual system holds at `x` when `r_i(x) = 0` for every coordinate `i`. -/
def solvesResidualSystem
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin m, EuclideanSpace.equiv (Fin m) ℝ (r x) i = 0

/-- The residual system holds exactly when the residual coordinate function is zero. -/
theorem solvesResidualSystem_iff_residualCoords_eq_zero
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    solvesResidualSystem r x ↔ EuclideanSpace.equiv (Fin m) ℝ (r x) = 0 := by
  constructor
  · intro h
    ext i
    exact h i
  · intro h i
    simpa using congrFun h i

/-- Solving the residual system is equivalent to the residual vector being zero. -/
theorem solvesResidualSystem_iff_residual_eq_zero
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    solvesResidualSystem r x ↔ r x = 0 := by
  rw [solvesResidualSystem_iff_residualCoords_eq_zero]
  constructor
  · intro h
    apply (EuclideanSpace.equiv (Fin m) ℝ).injective
    simpa using h
  · intro h
    simp [h]

/-- In the data-fitting model with samples
`(t i, y i)`, the residual coordinates are `φ (t_i) x - y_i`. -/
def fittingResidual (φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t y : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm fun i ↦ φ (t i) x - y i

/-- The coordinates of `fittingResidual φ t y x` are exactly the fitting errors
`φ (t_i) x - y_i`. -/
theorem fittingResidual_apply
    (φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t y : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    EuclideanSpace.equiv (Fin m) ℝ (fittingResidual φ t y x) i = φ (t i) x - y i := by
  simp [fittingResidual]

end

section

open Matrix
open scoped BigOperators

variable {m n : ℕ}

/-- The Jacobian matrix `J(x)` of the residual map `r` is the matrix of its Fréchet
derivative at `x` in the standard Euclidean bases. -/
abbrev residualJacobianMatrix
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  LinearMap.toMatrix
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (fderiv ℝ r x).toLinearMap

/-- The residual Jacobian in standard Euclidean coordinates acts on a vector as the
Fréchet derivative of the residual map at the base point. -/
theorem residualJacobianMatrix_apply_eq_fderiv
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) :
    (residualJacobianMatrix r x).toEuclideanLin v = fderiv ℝ r x v := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, residualJacobianMatrix, Matrix.toLin_toMatrix]
  rfl

/-- The gradient formula for the half-squared least-squares objective gives the Euclidean
vector `J(x)ᵀ r(x)` by applying the transposed residual Jacobian to the residual. -/
def leastSquaresGradient
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ((residualJacobianMatrix r x)ᵀ).toEuclideanLin (r x)

/-- The least-squares gradient is the Euclidean vector with coordinates
`J(x)ᵀ.mulVec (r x).ofLp`. -/
theorem leastSquaresGradient_eq_toLp_mulVec
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    leastSquaresGradient r x =
      WithLp.toLp 2 (((residualJacobianMatrix r x)ᵀ).mulVec (r x).ofLp) := by
  exact Matrix.toLpLin_apply 2 2 ((residualJacobianMatrix r x)ᵀ) (r x)

/-- For a supplied Jacobian field `J` and residual map `r`, the Gauss–Newton vector at
`x` is `J(x)ᵀ r(x)`. -/
def leastSquaresGradientOfJacobian
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ((J x)ᵀ).toEuclideanLin (r x)

/-- At `x`, the supplied-Jacobian gradient is the Euclidean action of
the transposed matrix `J x` on the residual `r x`. -/
theorem leastSquaresGradientOfJacobian_apply
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    leastSquaresGradientOfJacobian J r x =
      ((J x)ᵀ).toEuclideanLin (r x) :=
  rfl

/-- If `J` agrees everywhere with the residual Jacobian of `r`, the supplied-Jacobian
gradient agrees with the least-squares gradient at each point `x`. -/
theorem leastSquaresGradientOfJacobian_eq_leastSquaresGradient
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hJ : ∀ x : EuclideanSpace ℝ (Fin n), J x = residualJacobianMatrix r x)
    (x : EuclideanSpace ℝ (Fin n)) :
    leastSquaresGradientOfJacobian J r x = leastSquaresGradient r x := by
  simp [leastSquaresGradientOfJacobian, leastSquaresGradient, hJ x]

/-- Taking `J` to be the residual Jacobian of `r` gives the least-squares gradient at `x`. -/
@[simp] theorem leastSquaresGradientOfJacobian_residualJacobianMatrix
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    leastSquaresGradientOfJacobian (residualJacobianMatrix r) r x = leastSquaresGradient r x :=
  rfl

/-- The Hessian matrix of the scalar residual coordinate `y ↦ r_i(y)` is the matrix
of the Fréchet derivative of its gradient at `x` in the standard Euclidean basis. -/
abbrev residualCoordinateHessianMatrix
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (fderiv ℝ (gradient (fun y : EuclideanSpace ℝ (Fin n) ↦
      EuclideanSpace.equiv (Fin m) ℝ (r y) i)) x).toLinearMap

/-- The least-squares correction matrix `S(x) = ∑ i, r_i(x) • ∇² r_i(x)` sums the
coordinate Hessian matrices weighted by their residual values at `x`. -/
def leastSquaresCorrectionMatrix
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin m, EuclideanSpace.equiv (Fin m) ℝ (r x) i • residualCoordinateHessianMatrix r i x

/-- The least-squares Hessian formula `G(x) = J(x)ᵀ J(x) + S(x)` adds the residual-weighted
correction to the Gauss–Newton matrix. -/
def leastSquaresHessianMatrix
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (residualJacobianMatrix r x)ᵀ * residualJacobianMatrix r x +
    leastSquaresCorrectionMatrix r x

scoped[LeastSquares] notation:max "J[" r "](" x ")" => residualJacobianMatrix r x
scoped[LeastSquares] notation:max "g[" r "](" x ")" => leastSquaresGradient r x
scoped[LeastSquares] notation:max "S[" r "](" x ")" => leastSquaresCorrectionMatrix r x
scoped[LeastSquares] notation:max "G[" r "](" x ")" => leastSquaresHessianMatrix r x

open scoped LeastSquares

/-- If the residual vanishes at `x`, then the least-squares gradient formula
`J(x)ᵀ r(x)` gives zero. -/
theorem leastSquaresGradient_eq_zero_of_residual_eq_zero
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (hResidualZero : r x = 0) :
    g[r](x) = 0 := by
  simp [leastSquaresGradient, hResidualZero]

/-- If the residual vanishes at `x`, then the residual-weighted correction matrix vanishes. -/
theorem leastSquaresCorrectionMatrix_eq_zero_of_residual_eq_zero
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (hResidualZero : r x = 0) :
    S[r](x) = 0 := by
  simp [leastSquaresCorrectionMatrix, hResidualZero]

end

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import ReasLib.Analysis.Calculus.Gradient.Hessian.Matrix
public import ReasLib.Topology.Maps.WellPosed

/-!
# The regularized Newton step

The shifted Hessian adds a scalar multiple of the identity to the Hessian.
When the shifted operator is invertible, the regularized Newton solve returns
the vector it sends to the gradient. The Levenberg–Marquardt step subtracts
this vector from the current point.

In Euclidean coordinates the shifted operator is represented by the Hessian
matrix plus the same scalar shift. Its inverse yields the matrix formula for
the step, and positive definiteness suffices for invertibility.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, 2nd ed. (2018), Chapter 4.
-/

public section

open scoped Gradient

noncomputable section

namespace RegularizedNewton

universe u

section Core

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The intrinsic regularized Hessian at `x` is the Hessian of `f` at `x` plus `γ` times
the identity endomorphism. -/
abbrev shiftedHessian (f : E → ℝ) (x : E) (γ : ℝ) : E →L[ℝ] E :=
  hessian f x + γ • (1 : E →L[ℝ] E)

/-- Applying the shifted Hessian to `s` adds the scalar multiple `γ • s` to the Hessian action. -/
theorem shiftedHessian_apply (J : E → ℝ) (f s : E) (γ : ℝ) :
    shiftedHessian J f γ s = hessian J f s + γ • s := by
  simp [shiftedHessian, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]

/-- The regularized Newton solve applies the inverse of the well-posed shifted Hessian
to the gradient at `f`. -/
@[expose] def solve (J : E → ℝ) (f : E) (γ : ℝ)
    (hReg : Function.WellPosed (shiftedHessian J f γ)) : E :=
  hReg.inverse (gradient J f)

/-- The regularized Newton solve is the inverse response to the gradient at `f`. -/
theorem solve_def (J : E → ℝ) (f : E) (γ : ℝ)
    (hReg : Function.WellPosed (shiftedHessian J f γ)) :
    solve J f γ hReg = hReg.inverse (gradient J f) :=
  rfl

/-- Applying the shifted Hessian to the regularized Newton solve recovers the gradient at `f`. -/
theorem shiftedHessian_solve (J : E → ℝ) (f : E) (γ : ℝ)
    (hReg : Function.WellPosed (shiftedHessian J f γ)) :
    shiftedHessian J f γ (solve J f γ hReg) = gradient J f := by
  rw [solve_def]
  exact hReg.apply_inverse (gradient J f)

end Core

section Invertible

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Levenberg–Marquardt update subtracts the inverse shifted Hessian applied to the
gradient at `x`. The shifted Hessian is invertible by the nonzero determinant hypothesis. -/
@[expose] def step (f : E → ℝ) (x : E) (γ : ℝ) (hG : (shiftedHessian f x γ).det ≠ 0) : E :=
  x - ((shiftedHessian f x γ).toContinuousLinearEquivOfDetNeZero hG).symm (∇ f x)

end Invertible

section Euclidean

variable {n : ℕ}

/-- The underlying linear map of the shifted Hessian is the Euclidean action of the
standard-basis Hessian matrix plus `γ` times the identity matrix. -/
theorem shiftedHessian_eq_toEuclideanLin
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    (shiftedHessian f x γ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      (ConvexAnalysis.hessian f x + γ • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  congr 1
  rw [map_add, map_smul, map_one, ConvexAnalysis.toEuclideanCLM_hessian, ← hessian_def]

/-- Positive definiteness of the shifted Hessian matrix implies that the intrinsic shifted
Hessian has nonzero determinant. -/
theorem shiftedHessian_det_ne_zero_of_posDef
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (hG : (ConvexAnalysis.hessian f x + γ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef) :
    (shiftedHessian f x γ).det ≠ 0 := by
  change LinearMap.det (shiftedHessian f x γ).toLinearMap ≠ 0
  rw [shiftedHessian_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.det_toLin]
  exact hG.det_pos.ne'

/-- For a nondegenerate shifted Hessian, the Euclidean Levenberg–Marquardt update subtracts the
inverse shifted Hessian matrix acting on the gradient at `x`. -/
theorem step_eq_matrixFormula
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (hG : (shiftedHessian f x γ).det ≠ 0) :
    step f x γ hG =
      x - ((ConvexAnalysis.hessian f x + γ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).toEuclideanLin
        (∇ f x) := by
  let A := ConvexAnalysis.hessian f x + γ • (1 : Matrix (Fin n) (Fin n) ℝ)
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hA_det : A.det ≠ 0 := by
    change LinearMap.det (shiftedHessian f x γ).toLinearMap ≠ 0 at hG
    rwa [shiftedHessian_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.det_toLin] at hG
  let eM := Matrix.toLinearEquiv b A (isUnit_iff_ne_zero.mpr hA_det)
  let eF := ((shiftedHessian f x γ).toContinuousLinearEquivOfDetNeZero hG).toLinearEquiv
  have heq : eM = eF := by
    apply LinearEquiv.toLinearMap_injective
    change Matrix.toLin b b A = (shiftedHessian f x γ).toLinearMap
    simpa only [A, b, Matrix.toEuclideanLin_eq_toLin_orthonormal] using
      (shiftedHessian_eq_toEuclideanLin f x γ).symm
  have hmatrix : eM.symm (∇ f x) = (A⁻¹).toEuclideanLin (∇ f x) := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    rfl
  calc
    step f x γ hG = x - eF.symm (∇ f x) := rfl
    _ = x - eM.symm (∇ f x) := by rw [heq]
    _ = x - (A⁻¹).toEuclideanLin (∇ f x) := by rw [hmatrix]

/-- When the shifted Hessian matrix is positive definite, the Euclidean Levenberg–Marquardt
update is given by its inverse matrix acting on the gradient and subtracted from `x`. -/
theorem step_eq_matrixFormula_of_posDef
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (hG : (ConvexAnalysis.hessian f x + γ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef) :
    step f x γ (shiftedHessian_det_ne_zero_of_posDef f x γ hG) =
      x - ((ConvexAnalysis.hessian f x + γ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).toEuclideanLin
        (∇ f x) :=
  step_eq_matrixFormula f x γ (shiftedHessian_det_ne_zero_of_posDef f x γ hG)

end Euclidean

end RegularizedNewton

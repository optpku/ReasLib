/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.GeneralizedJacobian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Matrix representations of generalized Jacobians

For maps between finite-dimensional real Euclidean spaces, `generalizedJacobianMatrix`
takes the standard-basis matrices of the operators in the generalized Jacobian.
The conversions between rectangular matrices and continuous linear maps are inverse
to one another. For square matrices, the conversion to operators takes multiplication
to composition and the identity matrix to the identity operator.
-/

@[expose] public section

noncomputable section

open scoped GeneralizedJacobian

variable {n m : ℕ}

/-- The standard-basis matrix of a continuous linear map between real Euclidean spaces. -/
abbrev jacobianMatrixOfMap (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin n) ℝ :=
  LinearMap.toMatrix
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    A.toLinearMap

/-- The continuous linear map represented by a rectangular real matrix in the standard
Euclidean bases. -/
abbrev jacobianMapOfMatrix (V : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (Matrix.toEuclideanLin V).toContinuousLinearMap

/-- Converting a Euclidean continuous linear map to its standard-basis matrix and back
recovers the map. -/
@[simp] theorem jacobianMapOfMatrix_jacobianMatrixOfMap
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    jacobianMapOfMatrix (jacobianMatrixOfMap A) = A := by
  ext x i
  simp [jacobianMapOfMatrix, jacobianMatrixOfMap, Matrix.toEuclideanLin_eq_toLin_orthonormal]

/-- Taking the standard-basis matrix of the Euclidean continuous linear map represented by
a rectangular real matrix recovers that matrix. -/
@[simp] theorem jacobianMatrixOfMap_jacobianMapOfMatrix (V : Matrix (Fin m) (Fin n) ℝ) :
    jacobianMatrixOfMap (jacobianMapOfMatrix V) = V := by
  simp [jacobianMapOfMatrix, jacobianMatrixOfMap, Matrix.toEuclideanLin_eq_toLin_orthonormal]

/-- The matrix generalized Jacobian consists of the standard-basis matrices of the continuous
linear maps in the generalized Jacobian of `F` at `x`. -/
def generalizedJacobianMatrix
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    Set (Matrix (Fin m) (Fin n) ℝ) :=
  Set.image jacobianMatrixOfMap ((∂ F) x)

/-- A matrix belongs to the matrix generalized Jacobian exactly when it is the standard-basis
matrix of a continuous linear map in the intrinsic generalized Jacobian. -/
theorem mem_generalizedJacobianMatrix_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (V : Matrix (Fin m) (Fin n) ℝ) :
    V ∈ generalizedJacobianMatrix F x ↔
      ∃ A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m),
        A ∈ (∂ F) x ∧ jacobianMatrixOfMap A = V := by
  rfl

/-- For square matrices, the standard-basis continuous linear map agrees with the Euclidean
star algebra equivalence. -/
theorem jacobianMapOfMatrix_eq_toEuclideanCLM (V : Matrix (Fin n) (Fin n) ℝ) :
    jacobianMapOfMatrix V =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) V := by
  apply ContinuousLinearMap.coe_injective
  exact (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin V).symm

/-- The operator represented by a product of square matrices is the composition of the
operators represented by its factors, in the same order. -/
@[simp] theorem jacobianMapOfMatrix_mul (A B : Matrix (Fin n) (Fin n) ℝ) :
    jacobianMapOfMatrix (A * B) = jacobianMapOfMatrix A ∘L jacobianMapOfMatrix B := by
  simpa only [jacobianMapOfMatrix_eq_toEuclideanCLM, ContinuousLinearMap.mul_def] using
    map_mul (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A B

/-- The square identity matrix represents the identity operator on the corresponding Euclidean
space. -/
@[simp] theorem jacobianMapOfMatrix_one :
    jacobianMapOfMatrix (1 : Matrix (Fin n) (Fin n) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  simpa only [jacobianMapOfMatrix_eq_toEuclideanCLM, ContinuousLinearMap.one_def] using
    map_one (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))

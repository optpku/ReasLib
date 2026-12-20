/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import ReasLib.Analysis.Matrix.Frobenius
public import ReasLib.Analysis.Matrix.Symmetric

/-!
# Gram operators of matrix families

A finite family of real matrices defines a coefficient map that sends a vector to
the corresponding linear combination. The Gram matrix of the family uses the
Frobenius pairing on the matrices and represents a linear operator on coefficient space.
Its quadratic form is the squared Frobenius norm of the linear combination.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 7.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix.Norms.Frobenius

namespace Matrix

variable {ι m n : Type*}

/-- The coefficient map of a finite family of real matrices sends the Euclidean vector
`x` to the linear combination `∑ i, x i • A i`. -/
def linearCombination [Fintype ι] (A : ι → Matrix m n ℝ) :
    EuclideanSpace ℝ ι →ₗ[ℝ] Matrix m n ℝ :=
  (Fintype.linearCombination ℝ A).comp (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap

/-- The coefficient map evaluates to the sum of the matrices weighted by the coordinates of
the Euclidean vector. -/
theorem linearCombination_apply [Fintype ι] (A : ι → Matrix m n ℝ)
    (x : EuclideanSpace ℝ ι) : linearCombination A x = ∑ i, x i • A i :=
  rfl

/-- The Gram operator of a real matrix family is `L†L` for its Euclidean coefficient map `L`,
where the adjoint uses the Frobenius inner product on matrices. -/
def gramOperator [Fintype ι] [Fintype m] [Fintype n] (A : ι → Matrix m n ℝ) :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
  (linearCombination A).adjoint ∘ₗ linearCombination A

/-- Each entry of the Frobenius Gram matrix is the sum of the entrywise products of the
corresponding two matrices in the family. -/
theorem gram_apply_eq_sum_mul [Fintype m] [Fintype n] (A : ι → Matrix m n ℝ) (i j : ι) :
    gram ℝ A i j = ∑ a, ∑ b, A i a b * A j a b := by
  rw [gram_apply, frobenius_inner_eq_sum_mul]

/-- The quadratic form of the Gram operator is the squared Frobenius norm of the
coefficient-weighted matrix sum, expressed as the sum of its entrywise self-products. -/
theorem inner_gramOperator_self [Fintype ι] [Fintype m] [Fintype n]
    (A : ι → Matrix m n ℝ) (x : EuclideanSpace ℝ ι) :
    inner ℝ (gramOperator A x) x =
      ∑ a, ∑ b, linearCombination A x a b * linearCombination A x a b := by
  rw [gramOperator, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
    frobenius_inner_eq_sum_mul]

/-- The matrix of the Gram operator in the standard orthonormal basis of the Euclidean
coefficient space is the Frobenius Gram matrix of the family. -/
theorem toMatrixOrthonormal_gramOperator [Fintype ι] [DecidableEq ι] [Fintype m] [Fintype n]
    (A : ι → Matrix m n ℝ) :
    LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun ι ℝ) (gramOperator A) = gram ℝ A := by
  have hb (i : ι) : linearCombination A (EuclideanSpace.basisFun ι ℝ i) = A i := by
    rw [EuclideanSpace.basisFun_apply]
    change Fintype.linearCombination ℝ A (Pi.single i 1) = A i
    rw [Fintype.linearCombination_apply_single, one_smul]
  ext i j
  rw [LinearMap.toMatrixOrthonormal_apply_apply, gramOperator, LinearMap.comp_apply,
    LinearMap.adjoint_inner_right, hb i, hb j, gram_apply]

/-- Interpreting the Frobenius Gram matrix in standard Euclidean coordinates gives the
intrinsic Gram operator of the matrix family. -/
theorem gramOperator_eq_toEuclideanLin_gram [Fintype ι] [DecidableEq ι] [Fintype m] [Fintype n]
    (A : ι → Matrix m n ℝ) :
    gramOperator A = toEuclideanLin (gram ℝ A) := by
  apply (LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun ι ℝ)).injective
  change LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun ι ℝ) (gramOperator A) =
    LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun ι ℝ) (toEuclideanLin (gram ℝ A))
  rw [toMatrixOrthonormal_gramOperator, toEuclideanLin_eq_toLin_orthonormal]
  exact (LinearMap.toMatrix_toLin (EuclideanSpace.basisFun ι ℝ).toBasis
    (EuclideanSpace.basisFun ι ℝ).toBasis (gram ℝ A)).symm

end Matrix

namespace RealSymmetricMatrixSpace

open Matrix

variable {ι : Type*} {n : ℕ} [Fintype ι]

/-- The Euclidean coefficient map of a finite family of symmetric matrices is the
ambient coefficient sum restricted to the symmetric submodule. -/
abbrev coefficientMap
    (A : ι → selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    EuclideanSpace ℝ ι →ₗ[ℝ] selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) :=
  LinearMap.codRestrict (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))
    (Matrix.linearCombination fun i ↦ (A i : Matrix (Fin n) (Fin n) ℝ)) fun y ↦ by
      simpa [Matrix.linearCombination_apply] using (∑ i, y i • A i).property

/-- The ambient matrix underlying the symmetric coefficient map is the sum of
the ambient coefficients weighted by the Euclidean coordinates. -/
@[simp] theorem coe_coefficientMap_apply
    (A : ι → selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))
    (y : EuclideanSpace ℝ ι) :
    (coefficientMap A y : Matrix (Fin n) (Fin n) ℝ) =
      ∑ i, y i • (A i : Matrix (Fin n) (Fin n) ℝ) :=
  rfl

/-- The symmetric coefficient map evaluates to the weighted sum within the symmetric submodule. -/
@[simp] theorem coefficientMap_apply
    (A : ι → selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))
    (y : EuclideanSpace ℝ ι) :
    coefficientMap A y = ∑ i, y i • A i := by
  apply Subtype.ext
  simpa only [Submodule.coe_sum, Submodule.coe_smul] using coe_coefficientMap_apply A y

end RealSymmetricMatrixSpace

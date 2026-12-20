/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.Frobenius
public import ReasLib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Trace representations of linear maps and their adjoints

A family of real matrices `Aᵢ` defines a linear map from matrices to
Euclidean space with coordinates `trace (Aᵢᵀ X)`. With the Frobenius inner
product on matrices, the adjoint sends a vector `y` to the linear
combination of the matrices with coefficients `yᵢ`. The same adjoint
formula applies to any linear map with those coordinate pairings.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 1.
-/

open scoped BigOperators Matrix Matrix.Norms.Frobenius RealInnerProductSpace

@[expose] public section

noncomputable section

section

variable {m n k : ℕ}

/-- A family of real matrices defines a linear map taking each matrix to its vector of trace
pairings with the family. -/
def matrixTraceRepresentation (A : Fin k → Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun X := (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦ Matrix.trace ((A i)ᵀ * X)
  map_add' X Y := by
    ext i
    simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' c X := by
    ext i
    simp [Matrix.mul_smul, Matrix.trace_smul]

/-- Each coordinate of the trace representation is the trace pairing with the corresponding
real matrix. -/
@[simp] theorem matrixTraceRepresentation_apply
    (A : Fin k → Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin k) :
    matrixTraceRepresentation A X i = Matrix.trace ((A i)ᵀ * X) := by
  change
    ((EuclideanSpace.equiv (Fin k) ℝ)
      ((EuclideanSpace.equiv (Fin k) ℝ).symm fun j ↦ Matrix.trace ((A j)ᵀ * X))) i =
      Matrix.trace ((A i)ᵀ * X)
  simp

/-- The trace pairing with a finite linear combination of real matrices is the corresponding
linear combination of their trace pairings. -/
private theorem trace_sum_smul_transpose_mul
    (A : Fin k → Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin k)) :
    Matrix.trace (((∑ i, y i • A i)ᵀ) * X) =
      ∑ i, y i * Matrix.trace ((A i)ᵀ * X) := by
  rw [show (∑ i, y i • A i) = ∑ i ∈ Finset.univ, y i • A i by simp]
  rw [Matrix.transpose_sum, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul]
  simp [smul_eq_mul]

/-- A real linear map whose coordinates are prescribed trace pairings equals the trace
representation of that matrix family. -/
theorem eq_matrixTraceRepresentation
    {𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin k)}
    {A : Fin k → Matrix (Fin m) (Fin n) ℝ}
    (h𝒜 : ∀ X i, 𝒜 X i = Matrix.trace ((A i)ᵀ * X)) :
    𝒜 = matrixTraceRepresentation A := by
  ext X i
  simpa using h𝒜 X i

/-- The Euclidean pairing of a trace representation with a vector equals the Frobenius
pairing with the vector-weighted sum of the matrix family. -/
theorem matrixTraceRepresentation_adjoint
    (A : Fin k → Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin k)) :
    ⟪matrixTraceRepresentation A X, y⟫ =
      Matrix.trace (((∑ i, y i • A i)ᵀ) * X) := by
  calc
    ⟪matrixTraceRepresentation A X, y⟫ =
        ∑ i, y i * Matrix.trace ((A i)ᵀ * X) := by
      simpa [dotProduct] using
        EuclideanSpace.inner_eq_star_dotProduct (matrixTraceRepresentation A X) y
    _ = Matrix.trace (((∑ i, y i • A i)ᵀ) * X) :=
      (trace_sum_smul_transpose_mul A X y).symm

/-- The Frobenius adjoint of a trace representation sends a vector to the corresponding
linear combination of the matrix family. -/
theorem matrixTraceRepresentation_adjoint_eq
    (A : Fin k → Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin k)) :
    (matrixTraceRepresentation A).adjoint y = ∑ i, y i • A i := by
  apply ext_inner_left ℝ
  intro X
  rw [LinearMap.adjoint_inner_right, Matrix.inner_eq_trace_transpose_mul]
  exact matrixTraceRepresentation_adjoint A X y

/-- A real linear map represented by matrix trace pairings satisfies the Euclidean–Frobenius
adjoint identity with the vector-weighted sum of its representing matrices. -/
theorem matrix_trace_representation_adjoint
    {𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin k)}
    {A : Fin k → Matrix (Fin m) (Fin n) ℝ}
    (h𝒜 : ∀ X i, 𝒜 X i = Matrix.trace ((A i)ᵀ * X))
    (X : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin k)) :
    ⟪𝒜 X, y⟫ = Matrix.trace (((∑ i, y i • A i)ᵀ) * X) := by
  rw [eq_matrixTraceRepresentation h𝒜]
  exact matrixTraceRepresentation_adjoint A X y

/-- For a real linear map represented by matrix trace pairings, the coordinate dot product
equals the trace pairing with the vector-weighted sum of the representing matrices. -/
theorem matrix_trace_representation_adjoint_spec
    {𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin k)}
    {A : Fin k → Matrix (Fin m) (Fin n) ℝ}
    (h𝒜 : ∀ X i, 𝒜 X i = Matrix.trace ((A i)ᵀ * X))
    (X : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin k)) :
    ∑ i, (𝒜 X) i * y i = Matrix.trace (((∑ i, y i • A i)ᵀ) * X) := by
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using
    matrix_trace_representation_adjoint h𝒜 X y

/-- The Frobenius adjoint of a real linear map represented by matrix trace pairings sends
each vector to its linear combination of the representing matrices. -/
theorem matrix_trace_representation_adjoint_eq
    {𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin k)}
    {A : Fin k → Matrix (Fin m) (Fin n) ℝ}
    (h𝒜 : ∀ X i, 𝒜 X i = Matrix.trace ((A i)ᵀ * X))
    (y : EuclideanSpace ℝ (Fin k)) :
    𝒜.adjoint y = ∑ i, y i • A i := by
  rw [eq_matrixTraceRepresentation h𝒜]
  exact matrixTraceRepresentation_adjoint_eq A y

end

end

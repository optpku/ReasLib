module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import ReasLib.Analysis.Matrix.Frobenius

/-!
# Symmetric real matrices

The space of real symmetric square matrices, as the self-adjoint submodule of
`Matrix (Fin n) (Fin n) ℝ`, together with the membership law and the trace-pairing
formula identifying `trace (A * B)` with the Frobenius entrywise sum.
-/

open scoped BigOperators Matrix
open Matrix

noncomputable section

variable {n : ℕ}

/-- The real symmetric `n × n` matrices form the self-adjoint submodule of
`Matrix (Fin n) (Fin n) ℝ`. -/
public abbrev symmetricMatrices (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)

/-- A real square matrix belongs to `symmetricMatrices n` exactly when it equals its transpose. -/
public theorem mem_symmetricMatrices_iff {A : Matrix (Fin n) (Fin n) ℝ} :
    A ∈ symmetricMatrices n ↔ Aᵀ = A := by
  change IsSelfAdjoint A ↔ Aᵀ = A
  rw [← Matrix.isHermitian_iff_isSelfAdjoint]
  simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- For symmetric real matrices, the trace of the product equals the entrywise Frobenius sum. -/
public theorem matrixDotProduct_eq_sum_mul_symmetricMatrices
    (A B : symmetricMatrices n) :
    Matrix.trace ((A : Matrix (Fin n) (Fin n) ℝ) * (B : Matrix (Fin n) (Fin n) ℝ)) =
      ∑ i, ∑ j, (A : Matrix (Fin n) (Fin n) ℝ) i j * (B : Matrix (Fin n) (Fin n) ℝ) i j := by
  have hA : (A : Matrix (Fin n) (Fin n) ℝ)ᵀ = A := by
    change star (A : Matrix (Fin n) (Fin n) ℝ) = A
    exact A.property
  calc
    Matrix.trace ((A : Matrix (Fin n) (Fin n) ℝ) * (B : Matrix (Fin n) (Fin n) ℝ)) =
        Matrix.trace ((A : Matrix (Fin n) (Fin n) ℝ)ᵀ * (B : Matrix (Fin n) (Fin n) ℝ)) := by
          rw [hA]
    _ = ∑ i, ∑ j, (A : Matrix (Fin n) (Fin n) ℝ) i j * (B : Matrix (Fin n) (Fin n) ℝ) i j :=
      trace_transpose_mul_eq_sum_entrywise_mul
        (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)

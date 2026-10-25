import ReasLib.LinearAlgebra.Matrix

open scoped BigOperators Matrix

example {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.trace (Aᵀ * B) = ∑ i, ∑ j, A i j * B i j :=
  trace_transpose_mul_eq_sum_entrywise_mul A B

example {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ positiveSemidefiniteMatrices n ↔ A.PosSemidef :=
  mem_positiveSemidefiniteMatrices_iff A

example {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.IsGeneralizedDiag ↔ A.IsDiag := Matrix.isGeneralizedDiag_iff_isDiag A

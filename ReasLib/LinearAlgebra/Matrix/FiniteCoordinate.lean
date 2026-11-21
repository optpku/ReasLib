module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic

@[expose] public section

/-- An `n`-dimensional row vector over `ℝ`, represented as a `1 × n` matrix. -/
abbrev RowVector (n : ℕ) : Type := Matrix (Fin 1) (Fin n) ℝ

/-- An `n`-dimensional column vector over `ℝ`, represented as an `n × 1` matrix. -/
abbrev ColumnVector (n : ℕ) : Type := Matrix (Fin n) (Fin 1) ℝ

/-- Transpose sends a row vector to its corresponding column vector. -/
def rowVectorTranspose {n : ℕ} (x : RowVector n) : ColumnVector n := Matrix.transpose x

/-- Every column vector is the transpose of a row vector. -/
lemma columnVector_exists_as_transpose (n : ℕ) (y : ColumnVector n) :
    ∃ x : RowVector n, rowVectorTranspose x = y := by
  refine ⟨Matrix.transpose y, ?_⟩
  simpa [rowVectorTranspose] using Matrix.transpose_transpose y

/-- The standard basis row vector with coordinate `j` equal to one. -/
def standardBasisRowVector (n : ℕ) (j : Fin n) : RowVector n :=
  fun _ i => if i = j then 1 else 0

/-- Every row vector is the finite sum of its coordinates times the standard basis vectors. -/
theorem rowVector_eq_sum_standardBasisRowVector (n : ℕ) (x : RowVector n) :
    x = ∑ j : Fin n, (x 0 j) • standardBasisRowVector n j := by
  ext r i
  fin_cases r
  simp [Matrix.sum_apply, standardBasisRowVector]

/-- Transpose transports the standard basis expansion to column vectors. -/
theorem rowVectorTranspose_eq_sum_standardBasisTranspose (n : ℕ) (x : RowVector n) :
    rowVectorTranspose x =
      ∑ j : Fin n, (x 0 j) • rowVectorTranspose (standardBasisRowVector n j) := by
  simpa [rowVectorTranspose, Matrix.transpose_sum] using
    congrArg Matrix.transpose (rowVector_eq_sum_standardBasisRowVector n x)

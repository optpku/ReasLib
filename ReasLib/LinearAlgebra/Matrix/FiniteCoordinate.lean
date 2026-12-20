/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic

/-!
# Row and column vectors in finite coordinates

Real row and column vectors are represented by matrices with one row or one
column, respectively. Every column vector is the transpose of a row vector.
Every row vector is the sum of its coordinates times the standard basis row
vectors, and transposition gives the corresponding expansion in column vectors.
-/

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

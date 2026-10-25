/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
open scoped BigOperators Matrix
variable {m n : ℕ}

/-- The Frobenius pairing on real matrices is the trace formula `Tr(Aᵀ B)`, equivalently the sum
of the entrywise products. -/
public theorem trace_transpose_mul_eq_sum_entrywise_mul (A B : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.trace (Aᵀ * B) = ∑ i, ∑ j, A i j * B i j := by
  rw [show Matrix.trace (Aᵀ * B) = ∑ j, ∑ i, A i j * B i j by
    simp [Matrix.trace, Matrix.mul_apply]]
  rw [Finset.sum_comm]

/-- The trace `Matrix.trace (Aᵀ * A)` is the sum of the squares of the entries of `A`. -/
public theorem trace_transpose_mul_eq_sum_sq_entries (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.trace (Aᵀ * A) = ∑ i, ∑ j, A i j ^ 2 := by
  simpa [pow_two] using
    (trace_transpose_mul_eq_sum_entrywise_mul (A := A) (B := A))


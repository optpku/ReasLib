/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module
public import Mathlib.Data.Real.Star
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Star.Module
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import ReasLib.LinearAlgebra.Matrix.Trace
open scoped BigOperators Matrix
open Matrix
noncomputable section

/-- A real symmetric matrix is Hermitian. -/
public theorem Matrix.IsSymm.isHermitian_of_real {ι : Type*} {X : Matrix ι ι ℝ}
    (hX : X.IsSymm) : X.IsHermitian := by
  -- Over `ℝ`, Hermitian matrices are exactly symmetric matrices because conjugation is trivial.
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hX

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


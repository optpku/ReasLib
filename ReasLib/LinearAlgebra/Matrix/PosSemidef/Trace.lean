/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.Order.Star.Real

/-!
# Traces of products of positive semidefinite matrices

For real positive semidefinite matrices `A` and `B`, the trace of `A * B`
is nonnegative. Factoring `B` as `Cᵀ * C` and cycling the factors inside the
trace reduces the claim to nonnegativity of the trace of the positive
semidefinite matrix `C * A * Cᵀ`.
-/

open scoped MatrixOrder

public section

namespace Matrix.PosSemidef

/-- For positive semidefinite real matrices on a finite index type, the trace of
their product is nonnegative. -/
theorem trace_mul_nonneg
    {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ Matrix.trace (A * B) := by
  classical
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have htrace : 0 ≤ Matrix.trace (C * A * Cᴴ) :=
    (hA.mul_mul_conjTranspose_same C).trace_nonneg
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm] at htrace
  simpa [Matrix.mul_assoc, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using htrace

end Matrix.PosSemidef


module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.Order.Star.Real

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


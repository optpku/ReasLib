module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import ReasLib.Analysis.Matrix.Frobenius
public import ReasLib.LinearAlgebra.Matrix.Trace

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.Frobenius

/- Definition 1.29: the space `ℝ^{m × n}` is the real matrix space `Matrix (Fin m) (Fin n) ℝ`,
and its Frobenius pairing is the trace formula `Tr(Aᵀ B)`, equivalently the entrywise double sum. -/
#check (trace_transpose_mul_eq_sum_entrywise_mul : ∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ),
  Matrix.trace (Aᵀ * B) = ∑ i, ∑ j, A i j * B i j)

#check (Matrix.frobeniusInnerProductSpace : ∀ {m n : ℕ},
  InnerProductSpace ℝ (Matrix (Fin m) (Fin n) ℝ))

#check (Matrix.inner_eq_trace_transpose_mul : ∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ),
  inner ℝ A B = Matrix.trace (Bᵀ * A))

module

public import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_29
public import ReasLib.Analysis.Matrix.Frobenius
public import ReasLib.LinearAlgebra.Matrix.Trace

open scoped BigOperators Matrix Matrix.Norms.Frobenius

/- Definition 1.33: the Frobenius norm of a real matrix is `√(Matrix.trace (Aᵀ * A))`. -/
#check (frobenius_norm_eq_sqrt_trace_transpose_mul :
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ), ‖A‖ = √(Matrix.trace (Aᵀ * A)))

/- The trace `Matrix.trace (Aᵀ * A)` is the sum of the squares of the entries of `A`. -/
#check (trace_transpose_mul_eq_sum_sq_entries :
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
    Matrix.trace (Aᵀ * A) = ∑ i, ∑ j, A i j ^ 2)

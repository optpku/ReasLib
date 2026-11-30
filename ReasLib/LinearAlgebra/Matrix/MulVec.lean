module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

open scoped BigOperators Matrix

public section

namespace Matrix

variable {m n : ℕ}

/-- A real matrix-vector product is the sum of the matrix columns scaled by the
corresponding vector coordinates. -/
theorem mulVec_eq_sum_smul_cols
    (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    A *ᵥ x = ∑ j : Fin n, x j • A.col j := by
  -- Compare both sides coordinatewise and unfold the standard matrix multiplication formula.
  ext i
  simp [Matrix.mulVec_eq_sum, Matrix.col_apply, mul_comm]

end Matrix

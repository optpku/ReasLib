/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

/-!
# Matrix-vector multiplication as a column sum

For a rectangular real matrix, `Matrix.mulVec_eq_sum_smul_cols` expresses its product
with a vector as the sum of its columns weighted by the corresponding vector coordinates.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.5.
-/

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

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
-/

/-
The two diagonal-weighted identities are released under the following license.
SPDX-License-Identifier: MIT
SPDX-FileCopyrightText: 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
Authors: Shangtong Zhang
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

/-!
# Matrix-vector multiplication and diagonal weights

For a rectangular real matrix, `Matrix.mulVec_eq_sum_smul_cols` expresses its product
with a vector as the sum of its columns weighted by the corresponding vector coordinates.
Right multiplication by a diagonal matrix adds a weight to each column in this expansion
and yields a weighted coordinate sum when pairing two vectors.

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

/-- Applying a rectangular real matrix with its columns scaled by `d` to `x`
sums the columns scaled by the corresponding weights and vector coordinates. -/
lemma mul_diagonal_mulVec {m n : Type*} [DecidableEq n] [Fintype n]
    (d : n → ℝ) (x : n → ℝ) (A : Matrix m n ℝ) :
    (A * Matrix.diagonal d) *ᵥ x = ∑ i, d i • x i • A.col i := by
  ext j
  simp [mulVec_apply_eq_sum, Finset.sum_apply, Pi.smul_apply, col_apply,
    smul_eq_mul, mul_left_comm, mul_comm]

/-- The dot product of `x` multiplied on the right by the real diagonal matrix
with entries `d` and the vector `y` is the sum of the coordinate products weighted by `d`. -/
lemma vecMul_diagonal_dotProduct {m : Type*} [Fintype m] [DecidableEq m]
    (d x y : m → ℝ) :
    x ᵥ* Matrix.diagonal d ⬝ᵥ y = ∑ i, d i * x i * y i := by
  simp [dotProduct, vecMul_diagonal, mul_comm (x _) (d _)]

end Matrix

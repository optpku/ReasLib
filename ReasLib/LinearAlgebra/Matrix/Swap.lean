/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.Swap

/-!
# Swapping matrix rows and columns

Multiplication by a swap matrix on the left permutes row indices by a
transposition, while multiplication on the right permutes column
indices. A column swap preserves unimodularity over the integers
because the swap matrix is its own inverse and has unit determinant.
-/

@[expose] public section

/-- Right multiplication by a
swap matrix evaluates a column at the swapped index. -/
lemma Matrix.mul_swap_apply_equiv {R m n : Type*} [Semiring R] [Fintype n] [DecidableEq n]
    (A : Matrix m n R) (i j k : n) (a : m) :
    (A * Matrix.swap R i j) a k = A a (Equiv.swap i j k) := by
  -- Split according to whether the requested column is one of the two exchanged columns.
  by_cases hki : k = i
  · subst k
    rw [Matrix.mul_swap_apply_left, Equiv.swap_apply_left]
  · by_cases hkj : k = j
    · subst k
      rw [Matrix.mul_swap_apply_right, Equiv.swap_apply_right]
    · rw [Matrix.mul_swap_of_ne hki hkj]
      rw [Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- Left multiplication by a
swap matrix evaluates a row at the swapped index. -/
lemma Matrix.swap_mul_apply_equiv {R m n : Type*} [Semiring R] [Fintype n] [DecidableEq n]
    (A : Matrix n m R) (i j k : n) (a : m) :
    (Matrix.swap R i j * A) k a = A (Equiv.swap i j k) a := by
  -- Split according to whether the requested row is one of the two exchanged rows.
  by_cases hki : k = i
  · subst k
    rw [Matrix.swap_mul_apply_left, Equiv.swap_apply_left]
  · by_cases hkj : k = j
    · subst k
      rw [Matrix.swap_mul_apply_right, Equiv.swap_apply_right]
    · rw [Matrix.swap_mul_of_ne hki hkj]
      rw [Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- Multiplying a unimodular
integer matrix by a column swap remains unimodular. -/
lemma Matrix.isUnit_det_mul_swap {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (hU : IsUnit U.det) (i j : Fin n) :
    IsUnit (U * Matrix.swap ℤ i j).det := by
  -- The swap is its own matrix inverse, hence has unit determinant.
  rw [Matrix.det_mul]
  exact hU.mul (Matrix.isUnit_det_of_right_inverse (Matrix.swap_mul_self i j))

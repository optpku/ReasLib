/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card

/-!
# Cauchy–Schwarz for finite sums

Applying Cauchy–Schwarz to a real sequence indexed by `Fin n` and the constant
sequence of ones bounds the square of its sum by `n` times the sum of its squares.
-/

public section

/-- Cauchy-Schwarz for `Fin n`: the square of the sum is bounded by `n` times the sum of squares. -/
lemma sum_sq_le_n_mul_sum_sq {n : Nat} (u : Fin n → Real) :
    (Finset.univ.sum u) ^ 2 ≤ (n : Real) * Finset.univ.sum (fun i => (u i) ^ 2) := by
  simpa [mul_comm] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) u)

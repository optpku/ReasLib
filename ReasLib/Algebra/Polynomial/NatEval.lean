/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Monotonicity of natural polynomial evaluation

`Polynomial.monotone_nat_eval` shows that `p.eval a ≤ p.eval b` whenever
`a ≤ b` for natural inputs and a polynomial with natural coefficients.
The proof uses that constants, sums, and monomials with natural coefficients
preserve order.
-/

public section

/-- Evaluation of a polynomial with natural coefficients is monotone. -/
theorem Polynomial.monotone_nat_eval (p : Polynomial ℕ) : Monotone p.eval := by
  -- Constants are fixed, while sums and positive-degree monomials preserve order.
  refine Polynomial.induction_on p ?_ ?_ ?_
  · intro c a b hab
    simp
  · intro q r hq hr a b hab
    simpa only [Polynomial.eval_add] using Nat.add_le_add (hq hab) (hr hab)
  · intro k c _ a b hab
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab (k + 1))

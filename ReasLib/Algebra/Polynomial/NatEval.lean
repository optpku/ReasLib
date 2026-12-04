module

public import Mathlib.Algebra.Polynomial.Eval.Defs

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

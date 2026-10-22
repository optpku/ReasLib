module

public import ReasLib.Data.Nat.Induction
public import ReasLib.Algebra.Factorial
public import ReasLib.Algebra.Field.GeometricSum

@[expose] public section

/- Theorem 0.3.6 (principle of induction). Let `P : ℕ → Prop`. If the basis
statement `P 1` holds and `P n → P (n + 1)` for every natural number `n`, then
`P (n + 1)` holds for every natural number `n`. -/
#check (Nat.induction_from_one :
  ∀ (P : ℕ → Prop), P 1 → (∀ n, P n → P (n + 1)) → ∀ n : ℕ, P (n + 1))

#check (ReasLib.pow_two_le_factorial_succ : ∀ n : ℕ, 2 ^ n ≤ Nat.factorial (n + 1))

/- Example 0.3.7: For every natural number `n`, the inequality `2^(n - 1) ≤ n!` holds,
including at zero with truncated natural subtraction. -/
#check (ReasLib.pow_two_pred_le_factorial : ∀ n : ℕ, 2 ^ (n - 1) ≤ Nat.factorial n)

/- Example 0.3.8: For any real `c ≠ 1` and any natural number `n`, the finite geometric
sum satisfies `1 + c + c^2 + ⋯ + c^n = (1 - c^(n+1)) / (1 - c)`. -/
#check (ReasLib.geometric_sum_closed_form : ∀ {c : ℝ}, c ≠ 1 → ∀ n : ℕ,
  (Finset.sum (Finset.range (n + 1)) fun i => c ^ i) = (1 - c ^ (n + 1)) / (1 - c))

/- Theorem 0.3.9 (principle of strong induction). Let `P : ℕ → Prop`. If `P 1` holds
and truth of `P k` for all `1 ≤ k ≤ n` implies `P (n + 1)` for every natural number
`n`, then `P (n + 1)` holds for every natural number `n`. -/
#check (Nat.strong_induction_from_one : ∀ (P : ℕ → Prop), P 1 →
  (∀ n, (∀ k, 1 ≤ k → k ≤ n → P k) → P (n + 1)) → ∀ n : ℕ, P (n + 1))

end

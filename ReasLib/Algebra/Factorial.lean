/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Falling products and factorial bounds

The real product of the factors `n - i` for `0 ≤ i < k` equals `n! / (n - k)!`
when `k ≤ n`. If `n < k`, the factor at `i = n` makes the product zero.

The module also proves the natural-number bounds `2 ^ n ≤ (n + 1)!` and
`2 ^ (n - 1) ≤ n!`, with subtraction in the second exponent taken in `ℕ`.
-/

@[expose] public section

namespace ReasLib

/-- A real falling product of length at most its natural starting value is a factorial ratio. -/
lemma prod_range_sub_natCast_eq_factorial_div
    (n : ℕ) {k : ℕ} (hk : k ≤ n) :
    Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) =
      (Nat.factorial n : ℝ) / (Nat.factorial (n - k) : ℝ) := by
  have hProdDesc :
      Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) = (n.descFactorial k : ℝ) := by
    have hEq :
        Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) =
          Finset.prod (Finset.range k) (fun i => ((n - i : ℕ) : ℝ)) := by
      refine Finset.prod_congr rfl ?_
      intro i hi
      rw [Nat.cast_sub]
      exact le_trans (Nat.le_of_lt (Finset.mem_range.mp hi)) hk
    rw [hEq]
    simp [Nat.descFactorial_eq_prod_range]
  have hFacNeZero : (Nat.factorial (n - k) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (n - k)
  have hNat : (n - k).factorial * n.descFactorial k = n.factorial :=
    Nat.factorial_mul_descFactorial hk
  have hCast :
      (Nat.factorial (n - k) : ℝ) * (n.descFactorial k : ℝ) = (Nat.factorial n : ℝ) := by
    exact_mod_cast hNat
  have hDescRatio :
      (n.descFactorial k : ℝ) = (Nat.factorial n : ℝ) / (Nat.factorial (n - k) : ℝ) := by
    apply (eq_div_iff hFacNeZero).2
    simpa [mul_comm, mul_left_comm, mul_assoc] using hCast
  calc
    Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) = (n.descFactorial k : ℝ) := hProdDesc
    _ = (Nat.factorial n : ℝ) / (Nat.factorial (n - k) : ℝ) := hDescRatio

/-- A real falling product vanishes when its length exceeds its natural starting value. -/
lemma prod_range_sub_natCast_eq_zero
    (n : ℕ) {k : ℕ} (hnk : n < k) :
    Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) = 0 := by
  apply (Finset.prod_eq_zero_iff).2
  refine ⟨n, Finset.mem_range.mpr hnk, ?_⟩
  simp

/-- Two to a natural power is at most the factorial of its successor. -/
lemma pow_two_le_factorial_succ : ∀ n : ℕ, 2 ^ n ≤ Nat.factorial (n + 1) := by
  intro n
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have h2 : 2 ≤ n + 2 := by
        exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))
      calc
        2 ^ (n + 1) = 2 ^ n * 2 := by
          simp [pow_succ]
        _ ≤ Nat.factorial (n + 1) * (n + 2) := by
          exact Nat.mul_le_mul ih h2
        _ = Nat.factorial (n + 2) := by
          simp [Nat.factorial_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

/-- Two to the predecessor of a natural number is at most its factorial, including at zero. -/
theorem pow_two_pred_le_factorial : ∀ n : ℕ, 2 ^ (n - 1) ≤ Nat.factorial n := by
  intro n
  cases n with
  | zero =>
      simp
  | succ n =>
      simpa [Nat.succ_sub_one] using pow_two_le_factorial_succ n

end ReasLib

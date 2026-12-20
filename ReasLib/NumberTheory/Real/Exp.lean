/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.SpecialFunctions.FactorialSeries
public import ReasLib.NumberTheory.Rational.Denominator
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Irrationality of the real exponential at one

Multiplying the factorial series for `Real.exp 1` by `n!` makes its partial
sum through index `n` an integer. For `n ≥ 3`, the scaled tail lies strictly
between zero and one, so the product cannot be an integer. If `Real.exp 1`
were rational, choosing `n` at least as large as its denominator would make
that denominator divide `n!`, a contradiction.

## References

* Terence Tao, *Analysis II*, Section 4.5.
-/

public section

open scoped Topology

/-- For n at least three, n! times exp 1 is not an integer. -/
public theorem Real.factorial_mul_exp_one_not_integer
    (n : ℕ) (hn : 3 ≤ n) :
    ¬ ∃ m : ℤ, (n.factorial : ℝ) * (Real.exp 1) = (m : ℝ) := by
  intro hm
  rcases hm with ⟨m, hm⟩
  let S : ℝ := ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / (i.factorial : ℝ)
  let T : ℝ := ∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ)
  have hSplitSeries : (∑' j : ℕ, (1 : ℝ) / (j.factorial : ℝ)) = S + T := by
    have hsum : Summable (fun j : ℕ => (1 : ℝ) / (j.factorial : ℝ)) := by
      simpa using (Real.summable_pow_div_factorial (1 : ℝ))
    simpa [S, T, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      (hsum.sum_add_tsum_nat_add (n + 1)).symm
  have hEulerSplit : (Real.exp 1) = S + T := by
    calc
      (Real.exp 1) = ∑' j : ℕ, (1 : ℝ) / (j.factorial : ℝ) := by
        rw [Real.exp_eq_exp_ℝ]
        simpa using congrArg (fun f : ℝ → ℝ => f 1)
          (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ))
      _ = S + T := hSplitSeries
  have hScaledSplit :
      (n.factorial : ℝ) * (Real.exp 1) = (n.factorial : ℝ) * S + (n.factorial : ℝ) * T := by
    calc
      (n.factorial : ℝ) * (Real.exp 1) = (n.factorial : ℝ) * (S + T) := by rw [hEulerSplit]
      _ = (n.factorial : ℝ) * S + (n.factorial : ℝ) * T := by ring
  rcases Real.factorial_mul_sum_inv_factorial_isNatCast n with ⟨A, hA⟩
  have hTailBounds :
      0 < (n.factorial : ℝ) * T ∧ (n.factorial : ℝ) * T < 1 := by
    simpa [T] using Real.factorial_mul_tsum_tail_pos_and_lt_one n hn
  rcases hTailBounds with ⟨hTailPos, hTailLtOne⟩
  have hmEq : (m : ℝ) = (A : ℝ) + (n.factorial : ℝ) * T := by
    calc
      (m : ℝ) = (n.factorial : ℝ) * (Real.exp 1) := by simpa [hm] using hm.symm
      _ = (n.factorial : ℝ) * S + (n.factorial : ℝ) * T := hScaledSplit
      _ = (A : ℝ) + (n.factorial : ℝ) * T := by rw [hA]
  have hLower : (A : ℝ) < (m : ℝ) := by
    calc
      (A : ℝ) < (A : ℝ) + (n.factorial : ℝ) * T := by linarith [hTailPos]
      _ = (m : ℝ) := hmEq.symm
  have hUpper : (m : ℝ) < (A : ℝ) + 1 := by
    calc
      (m : ℝ) = (A : ℝ) + (n.factorial : ℝ) * T := hmEq
      _ < (A : ℝ) + 1 := by linarith [hTailLtOne]
  have hLowerInt : ((Int.ofNat A : ℤ) : ℝ) < (m : ℝ) := by
    simpa using hLower
  have hUpperInt : (m : ℝ) < (((Int.ofNat A : ℤ) + 1 : ℤ) : ℝ) := by
    simpa [Int.cast_add, Int.cast_one] using hUpper
  have hLowerNat : (Int.ofNat A : ℤ) < m := by exact_mod_cast hLowerInt
  have hUpperNat : m < (Int.ofNat A : ℤ) + 1 := by exact_mod_cast hUpperInt
  exact (not_lt_of_ge (Int.lt_add_one_iff.mp hUpperNat)) hLowerNat

/-- The real exponential of one is irrational. -/
public theorem Real.irrational_exp_one : Irrational (Real.exp 1) := by
  intro hRat
  rcases hRat with ⟨q, hq⟩
  have hden : q.den ∣ (max 3 q.den).factorial :=
    Nat.dvd_factorial (Nat.pos_of_ne_zero q.den_nz) (Nat.le_max_right 3 q.den)
  rcases Rat.exists_intCast_natCast_mul_of_den_dvd q _ hden with ⟨m, hm⟩
  apply Real.factorial_mul_exp_one_not_integer (max 3 q.den) (Nat.le_max_left 3 q.den)
  exact ⟨m, by rw [← hq]; exact hm⟩

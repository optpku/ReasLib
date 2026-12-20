/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Lower bounds for factorials

For every natural number `n`, the factorial `n!` is at least
`(n / 2)^(n / 2)` with real division and exponentiation. Counting the larger
factors gives the basic bound, with an additional factor accounting for odd
`n`. Taking base-two logarithms gives the lower bound
`(n / 2) * log₂ (n / 2)` for `log₂ (n!)`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.12.
-/

public section

/-- The top half of the factors in `n!` each contribute at least the natural quotient `n / 2`. -/
private lemma half_pow_half_le_factorial (n : ℕ) : (n / 2) ^ (n / 2) ≤ Nat.factorial n := by
  let k := n / 2
  have htwo_k_le_n : k + k ≤ n := by
    calc
      k + k = 2 * (n / 2) := by simp [k, two_mul]
      _ ≤ 2 * (n / 2) + n % 2 := Nat.le_add_right _ _
      _ = n := by exact Nat.div_add_mod n 2
  have hk_pow_le_fact_two_k : k ^ k ≤ Nat.factorial (k + k) := by
    calc
      k ^ k ≤ Nat.factorial k * (k + 1) ^ k := by
        have hfactorial_ge_one : 1 ≤ Nat.factorial k := Nat.succ_le_of_lt (Nat.factorial_pos k)
        have hpow_mono : k ^ k ≤ (k + 1) ^ k := by
          exact Nat.pow_le_pow_left (Nat.le_succ k) k
        exact le_trans hpow_mono (by
          simpa [one_mul] using Nat.mul_le_mul_right ((k + 1) ^ k) hfactorial_ge_one)
      _ ≤ Nat.factorial (k + k) := by
        have hfactorial :
            Nat.factorial k * (k + 1) ^ k ≤ Nat.factorial (k + k) :=
          Nat.factorial_mul_pow_le_factorial
        simpa [k, Nat.two_mul] using hfactorial
  -- Monotonicity of the factorial extends the bound from `2 * (n / 2)` to all of `n`.
  exact le_trans hk_pow_le_fact_two_k (Nat.factorial_le htwo_k_le_n)

/-- For every natural number `n`, `n!` bounds the real half-power
`((n : ℝ) / 2) ^ ((n : ℝ) / 2)`. -/
lemma Real.half_rpow_le_factorial (n : ℕ) :
    ((n : ℝ) / 2) ^ ((n : ℝ) / 2) ≤ Nat.factorial n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · -- The even case is exactly the integer half-power estimate.
    norm_num [Real.rpow_natCast]
    have hdiv : (k + k) / 2 = k := by omega
    have hnat : k ^ k ≤ Nat.factorial (k + k) := by
      simpa [hdiv] using half_pow_half_le_factorial (k + k)
    exact_mod_cast hnat
  · -- In the odd case, round the half-power up to `(k + 1)^(k + 1)` and compare with `(2k + 1)!`.
    have hhalf_eq : (((2 * k + 1 : ℕ) : ℝ) / 2) = (k : ℝ) + 1 / 2 := by
      have htwo : (2 : ℝ) ≠ 0 := by norm_num
      field_simp [htwo]
      norm_num [Nat.cast_add, Nat.cast_mul]
    have hbase_nonneg : 0 ≤ (((2 * k + 1 : ℕ) : ℝ) / 2) := by positivity
    have hbase_le :
        (((2 * k + 1 : ℕ) : ℝ) / 2) ≤ (k + 1 : ℝ) := by
      nlinarith [hhalf_eq]
    have hexp_nonneg : 0 ≤ (((2 * k + 1 : ℕ) : ℝ) / 2) := by positivity
    have hpow_base :
        ((((2 * k + 1 : ℕ) : ℝ) / 2) ^ (((2 * k + 1 : ℕ) : ℝ) / 2)) ≤
          (k + 1 : ℝ) ^ (((2 * k + 1 : ℕ) : ℝ) / 2) := by
      exact Real.rpow_le_rpow hbase_nonneg hbase_le hexp_nonneg
    have hbase_ge_one : 1 ≤ (k + 1 : ℝ) := by nlinarith
    have hexp_le :
        (((2 * k + 1 : ℕ) : ℝ) / 2) ≤ (k + 1 : ℝ) := by
      nlinarith [hhalf_eq]
    have hpow_exp :
        (k + 1 : ℝ) ^ (((2 * k + 1 : ℕ) : ℝ) / 2) ≤ (k + 1 : ℝ) ^ (k + 1 : ℝ) := by
      exact Real.rpow_le_rpow_of_exponent_le hbase_ge_one hexp_le
    have hnat :
        (k + 1) ^ (k + 1) ≤ Nat.factorial (2 * k + 1) := by
      have hfactorial_ge_one : 1 ≤ Nat.factorial k :=
        Nat.succ_le_of_lt (Nat.factorial_pos k)
      have hmul :
          Nat.factorial k * (k + 1) ^ (k + 1) ≤ Nat.factorial (k + (k + 1)) :=
        Nat.factorial_mul_pow_le_factorial
      have hpow_le :
          (k + 1) ^ (k + 1) ≤ Nat.factorial k * (k + 1) ^ (k + 1) := by
        simpa [one_mul] using
          Nat.mul_le_mul_right ((k + 1) ^ (k + 1)) hfactorial_ge_one
      exact le_trans hpow_le (by simpa [Nat.add_assoc, Nat.two_mul] using hmul)
    -- The natural-number factorial estimate closes the odd branch after rewriting the exponent.
    calc
      ((((2 * k + 1 : ℕ) : ℝ) / 2) ^ (((2 * k + 1 : ℕ) : ℝ) / 2))
          ≤ (k + 1 : ℝ) ^ (((2 * k + 1 : ℕ) : ℝ) / 2) := hpow_base
      _ ≤ (k + 1 : ℝ) ^ (k + 1 : ℝ) := hpow_exp
      _ = ((k + 1) ^ (k + 1) : ℕ) := by
        have hcast : (k + 1 : ℝ) = ((k + 1 : ℕ) : ℝ) := by exact_mod_cast rfl
        rw [hcast, Real.rpow_natCast, Nat.cast_pow]
      _ ≤ Nat.factorial (2 * k + 1) := by exact_mod_cast hnat

/-- The base-two logarithm of `n!` is at least
`((n : ℝ) / 2) * Real.logb 2 ((n : ℝ) / 2)`. -/
lemma Real.half_mul_log2_half_le_log2_factorial (n : ℕ) :
    ((n : ℝ) / 2) * Real.logb 2 ((n : ℝ) / 2) ≤
      Real.logb 2 (Nat.factorial n) := by
  by_cases hn : n = 0
  · -- The zero case collapses both sides to `0`.
    simp [hn]
  · have hhalf_pos : 0 < (n : ℝ) / 2 := by
      positivity
    have hhalf_rpow_pos : 0 < ((n : ℝ) / 2) ^ ((n : ℝ) / 2) := by
      exact Real.rpow_pos_of_pos hhalf_pos ((n : ℝ) / 2)
    have hlog :
        Real.logb 2 (((n : ℝ) / 2) ^ ((n : ℝ) / 2)) ≤ Real.logb 2 (Nat.factorial n) := by
      -- Apply monotonicity of `logb` to the half-power bound.
      exact Real.logb_le_logb_of_le (by norm_num) hhalf_rpow_pos (Real.half_rpow_le_factorial n)
    -- Rewrite the left-hand logarithm as the expected product.
    calc
      ((n : ℝ) / 2) * Real.logb 2 ((n : ℝ) / 2)
          = Real.logb 2 (((n : ℝ) / 2) ^ ((n : ℝ) / 2)) := by
              symm
              exact Real.logb_rpow_eq_mul_logb_of_pos hhalf_pos
      _ ≤ Real.logb 2 (Nat.factorial n) := hlog

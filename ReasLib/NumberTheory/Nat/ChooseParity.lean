/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.Nat.BinarySubmask
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Algebra.Ring.Parity

/-!
# Parity of binomial coefficients and binary submasks

The binomial coefficient `n.choose k` is odd exactly when every set bit of `k`
is also set in `n`. Lucas's theorem modulo two reduces the coefficient to the
product of the binomial coefficients of the corresponding binary digits. Each
factor is one precisely when the bit of `k` is at most the bit of `n`.
-/

@[expose] public section

namespace Nat

/-- The local Lucas factor at bit `i` equals one exactly when every set bit of `k` at `i` is set in `n`. -/
theorem choose_bit_eq_one_iff (n k i : ℕ) :
    (n / 2 ^ i % 2).choose (k / 2 ^ i % 2) = 1 ↔ (k.testBit i = true → n.testBit i = true) := by
  rw [← toNat_testBit, ← toNat_testBit]
  cases hn : n.testBit i <;> cases hk : k.testBit i <;> simp

/-- Under a bound on `k`, binary submasking is equivalent to implication on all lower bits. -/
theorem submask_iff_forall_lt {k n a : ℕ} (hk : k < 2 ^ a) :
    IsBinarySubmask k n ↔ ∀ i < a, k.testBit i = true → n.testBit i = true := by
  constructor
  · intro h i _ hi
    exact h i hi
  · intro h i hi
    by_cases hia : i < a
    · exact h i hia hi
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hk
        (Nat.pow_le_pow_right (by omega) (by omega)))] at hi
      simp at hi

/-- Binary submasking of natural numbers is equivalent to oddness of the corresponding binomial coefficient. -/
theorem isBinarySubmask_iff_odd_choose (k n : ℕ) :
    IsBinarySubmask k n ↔ Odd (n.choose k) := by
  classical
  set a := max n k + 1 with ha
  have hn : n < 2 ^ a := lt_of_le_of_lt (le_max_left n k) (by
    have := Nat.lt_two_pow_self (n := max n k)
    calc max n k < 2 ^ max n k := this
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega))
  have hk : k < 2 ^ a := lt_of_le_of_lt (le_max_right n k) (by
    have := Nat.lt_two_pow_self (n := max n k)
    calc max n k < 2 ^ max n k := this
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega))
  have hluc : n.choose k ≡ ∏ i ∈ Finset.range a,
      (n / 2 ^ i % 2).choose (k / 2 ^ i % 2) [MOD 2] :=
    Choose.lucas_theorem_nat hn hk
  have hodd : Odd (n.choose k) ↔
      (∏ i ∈ Finset.range a, (n / 2 ^ i % 2).choose (k / 2 ^ i % 2)) % 2 = 1 := by
    rw [Nat.odd_iff]
    exact ⟨fun h => by rwa [← hluc], fun h => by rwa [hluc]⟩
  have hfac : ∀ i, (n / 2 ^ i % 2).choose (k / 2 ^ i % 2) ≤ 1 := by
    intro i
    rw [← toNat_testBit, ← toNat_testBit]
    cases n.testBit i <;> cases k.testBit i <;> simp
  have hprod : (∏ i ∈ Finset.range a, (n / 2 ^ i % 2).choose (k / 2 ^ i % 2)) % 2 = 1 ↔
      ∀ i ∈ Finset.range a, (n / 2 ^ i % 2).choose (k / 2 ^ i % 2) = 1 := by
    constructor
    · intro h i hi
      by_contra hne
      have hzero : (n / 2 ^ i % 2).choose (k / 2 ^ i % 2) = 0 := by
        have := hfac i; omega
      rw [Finset.prod_eq_zero hi hzero] at h
      simp at h
    · intro h
      have hone : (∏ i ∈ Finset.range a, (n / 2 ^ i % 2).choose (k / 2 ^ i % 2)) = 1 := by
        rw [Finset.prod_congr rfl h]
        simp
      rw [hone]
  rw [hodd, hprod, submask_iff_forall_lt hk]
  exact ⟨fun h i hi => (choose_bit_eq_one_iff n k i).mpr (h i (Finset.mem_range.mp hi)),
    fun h i hi => (choose_bit_eq_one_iff n k i).mp (h i (Finset.mem_range.mpr hi))⟩

end Nat

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Source: https://github.com/openai/math
The bound for a pair of digits is adapted from the following files
at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0).
* lean/OAI/MathematicalPhysics/NavierStokes/ForcedComputation/Programs/LatticeArithmetic.lean
* lean/OAI/MathematicalPhysics/RapidForcing/MachineDigits.lean
-/

module

public import Mathlib.Algebra.BigOperators.Fin

/-!
# Sums of bounded natural numbers

Every natural number `a ≤ k * b` is a sum of exactly `b` terms from
`{0, …, k}`. The terms are represented by a function
`Fin b → Fin (k + 1)`. The construction takes a first term of `k`
when the remaining total exceeds `k`, and otherwise fills the tail
with zeros.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 4.12.
-/

public section

namespace Nat

/-- Every `a ≤ k b` can be written as a sum of `b` integers from
`{0, ..., k}`. -/
lemma exists_fin_sum_eq_of_le_mul
    (a b k : ℕ)
    (h : a ≤ k * b) :
    ∃ t : Fin b → Fin (k + 1), a = ∑ j, (t j : ℕ) := by
  induction b generalizing a with
  | zero =>
      have ha_zero : a = 0 := by omega
      subst ha_zero
      refine ⟨fun j ↦ Fin.elim0 j, ?_⟩
      simp
  | succ b ih =>
      by_cases hsmall : a ≤ k
      · refine ⟨Fin.cons ⟨a, Nat.lt_succ_of_le hsmall⟩ (fun _ ↦ 0), ?_⟩
        simp [Fin.sum_univ_succ]
      · have hk_lt_a : k < a := Nat.lt_of_not_ge hsmall
        have htail : a - k ≤ k * b := by
          rw [Nat.sub_le_iff_le_add]
          simpa [Nat.mul_add, Nat.mul_one, add_comm, add_left_comm, add_assoc] using h
        rcases ih (a - k) htail with ⟨t, ht⟩
        refine ⟨Fin.cons ⟨k, Nat.lt_succ_self k⟩ t, ?_⟩
        have hk_le_a : k ≤ a := Nat.le_of_lt hk_lt_a
        simpa [Fin.sum_univ_succ, ht, Nat.add_comm] using (Nat.sub_add_cancel hk_le_a).symm

/-- Appending a digit smaller than `b` to a number smaller than `B` gives a
number smaller than `b * B`. -/
theorem radix_pair_lt {b B a t : ℕ} (ha : a < b) (ht : t < B) : a + b * t < b * B := by
  calc
    a + b * t < b + b * t := Nat.add_lt_add_right ha _
    _ = b * (t + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ b * B := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt ht)

end Nat

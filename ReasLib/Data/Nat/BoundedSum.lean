/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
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

end Nat

module

public import Mathlib.Algebra.BigOperators.Fin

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

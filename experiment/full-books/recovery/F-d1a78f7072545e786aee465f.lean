import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap00.section03_part2
import ReasLib.Algebra.Factorial
import ReasLib.Algebra.Field.GeometricSum
import ReasLib.Data.Nat.Induction
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_d1a78f7072545e786aee465f



open scoped BigOperators

section Chap00
section Section03

universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

                                                                                
                                                                                      
                                                       

theorem recovered_0 (P : ℕ → Prop) (h₁ : P 1)
    (hstep : ∀ n, P n → P (n + 1)) : ∀ n : ℕ, P (n + 1) := by
  first
  | exact _root_.Nat.induction_from_one
  | exact _root_.Nat.induction_from_one (P := P) (h₁ := h₁) (hstep := hstep)
  | solve | apply _root_.Nat.induction_from_one <;> assumption
  | solve | symm; apply _root_.Nat.induction_from_one <;> assumption

#print axioms recovered_0
alias «principle_of_induction» := recovered_0

lemma recovered_1 : ∀ n : ℕ, 2 ^ n ≤ Nat.factorial (n + 1) := by
  first
  | exact _root_.ReasLib.pow_two_le_factorial_succ
  | solve | apply _root_.ReasLib.pow_two_le_factorial_succ <;> assumption
  | solve | symm; apply _root_.ReasLib.pow_two_le_factorial_succ <;> assumption

#print axioms recovered_1
alias «pow_two_le_factorial_succ» := recovered_1

theorem recovered_2 : ∀ n : ℕ, 2 ^ (n - 1) ≤ Nat.factorial n := by
  first
  | exact _root_.ReasLib.pow_two_pred_le_factorial
  | solve | apply _root_.ReasLib.pow_two_pred_le_factorial <;> assumption
  | solve | symm; apply _root_.ReasLib.pow_two_pred_le_factorial <;> assumption

#print axioms recovered_2
alias «pow_two_pred_le_factorial» := recovered_2

lemma recovered_3 (c : ℝ) (m : ℕ) :
    (c ^ m - 1) / (c - 1) = (1 - c ^ m) / (1 - c) := by
  by_cases hc : c = 1
  · subst hc
    simp
  · have h1 : c - 1 ≠ 0 := sub_ne_zero.mpr hc
    have h2 : 1 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
    field_simp [h1, h2]
    ring
#print axioms recovered_3
alias «rewrite_neg_ratio» := recovered_3

theorem recovered_4 {c : ℝ} (hc : c ≠ 1) (n : ℕ) :
    (Finset.sum (Finset.range (n + 1)) fun i => c ^ i) = (1 - c ^ (n + 1)) / (1 - c) := by
  first
  | exact _root_.ReasLib.geometric_sum_closed_form
  | exact _root_.ReasLib.geometric_sum_closed_form (c := c) (hc := hc) (n := n)
  | solve | apply _root_.ReasLib.geometric_sum_closed_form <;> assumption
  | solve | symm; apply _root_.ReasLib.geometric_sum_closed_form <;> assumption

#print axioms recovered_4
alias «geometric_sum_closed_form» := recovered_4

theorem recovered_5 (P : ℕ → Prop) (h₁ : P 1)
    (hstep : ∀ n, (∀ k, 1 ≤ k → k ≤ n → P k) → P (n + 1)) :
    ∀ n : ℕ, P (n + 1) := by
  first
  | exact _root_.Nat.strong_induction_from_one
  | exact _root_.Nat.strong_induction_from_one (P := P) (h₁ := h₁) (hstep := hstep)
  | solve | apply _root_.Nat.strong_induction_from_one <;> assumption
  | solve | symm; apply _root_.Nat.strong_induction_from_one <;> assumption

#print axioms recovered_5
alias «principle_of_strong_induction» := recovered_5
end Section03
end Chap00



end Recovery_F_d1a78f7072545e786aee465f

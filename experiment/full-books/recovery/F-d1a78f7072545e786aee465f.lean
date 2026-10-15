import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap00.section03_part2
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_d1a78f7072545e786aee465f



open scoped BigOperators

section Chap00
section Section03

universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

/-  Theorem 0.3.6 (principle of induction). Let `P : ℕ → Prop`. If (i) the basis
statement `P 1` holds and (ii) the induction step says `P n → P (n + 1)` for each `n`,
then `P (n + 1)` holds for every natural number `n`. -/

theorem recovered_0 (P : ℕ → Prop) (h₁ : P 1)
    (hstep : ∀ n, P n → P (n + 1)) : ∀ n : ℕ, P (n + 1) := by
  first
  | exact _root_.principle_of_induction
  | solve | apply _root_.principle_of_induction <;> assumption

#print axioms recovered_0

lemma recovered_1 : ∀ n : ℕ, 2 ^ n ≤ Nat.factorial (n + 1) := by
  first
  | exact _root_.pow_two_le_factorial_succ
  | solve | apply _root_.pow_two_le_factorial_succ <;> assumption

#print axioms recovered_1

theorem recovered_2 : ∀ n : ℕ, 2 ^ (n - 1) ≤ Nat.factorial n := by
  first
  | exact _root_.pow_two_pred_le_factorial
  | solve | apply _root_.pow_two_pred_le_factorial <;> assumption

#print axioms recovered_2

lemma recovered_3 (c : ℝ) (m : ℕ) :
    (c ^ m - 1) / (c - 1) = (1 - c ^ m) / (1 - c) := by
  first
  | exact _root_.rewrite_neg_ratio
  | solve | apply _root_.rewrite_neg_ratio <;> assumption

#print axioms recovered_3

theorem recovered_4 {c : ℝ} (hc : c ≠ 1) (n : ℕ) :
    (Finset.sum (Finset.range (n + 1)) fun i => c ^ i) = (1 - c ^ (n + 1)) / (1 - c) := by
  first
  | exact _root_.geometric_sum_closed_form
  | solve | apply _root_.geometric_sum_closed_form <;> assumption

#print axioms recovered_4

theorem recovered_5 (P : ℕ → Prop) (h₁ : P 1)
    (hstep : ∀ n, (∀ k, 1 ≤ k → k ≤ n → P k) → P (n + 1)) :
    ∀ n : ℕ, P (n + 1) := by
  first
  | exact _root_.principle_of_strong_induction
  | solve | apply _root_.principle_of_strong_induction <;> assumption

#print axioms recovered_5
end Section03
end Chap00



end Recovery_F_d1a78f7072545e786aee465f

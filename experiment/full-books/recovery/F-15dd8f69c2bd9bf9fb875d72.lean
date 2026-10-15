import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap02.section04
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_15dd8f69c2bd9bf9fb875d72




section Chap02
section Section04

/-  Definition 2.4.1: A real sequence `{xₙ}` is called a *Cauchy sequence* if
for every `ε > 0` there exists `M ∈ ℕ` such that for all `n, k ≥ M` we have
`|x n - x k| < ε`. -/

def recovered_0 (x : RealSequence) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, ∀ ⦃n k : ℕ⦄, M ≤ n → M ≤ k → |x n - x k| < ε

/-  The book's notion of a Cauchy sequence of real numbers coincides with the
standard `CauchySeq` predicate from mathlib. -/

example : @recovered_0 = @_root_.CauchySequence := rfl
#print axioms recovered_0

lemma recovered_1 (x : RealSequence) :
    CauchySequence x ↔ CauchySeq x := by
  first
  | exact _root_.cauchySequence_iff_cauchySeq
  | solve | apply _root_.cauchySequence_iff_cauchySeq <;> assumption

#print axioms recovered_1

lemma recovered_2 :
    CauchySequence (fun n : ℕ => (1 : ℝ) / (n.succ)) := by
  first
  | exact _root_.example_242_one_div_nat_cauchy
  | solve | apply _root_.example_242_one_div_nat_cauchy <;> assumption

#print axioms recovered_2

lemma recovered_3 (m : ℕ) :
    (-1 : ℝ) ^ (2 * m) = 1 ∧ (-1 : ℝ) ^ (2 * m + 1) = -1 := by
  first
  | exact _root_.neg_one_pow_even_odd
  | solve | apply _root_.neg_one_pow_even_odd <;> assumption

#print axioms recovered_3

lemma recovered_4 (m : ℕ) :
    |(-1 : ℝ) ^ (2 * m) - (-1 : ℝ) ^ (2 * m + 1)| = 2 := by
  first
  | exact _root_.neg_one_pow_consecutive_abs
  | solve | apply _root_.neg_one_pow_consecutive_abs <;> assumption

#print axioms recovered_4

lemma recovered_5 :
    ¬ CauchySequence (fun n : ℕ => (-1 : ℝ) ^ n.succ) := by
  first
  | exact _root_.example_243_neg_one_pow_not_cauchy
  | solve | apply _root_.example_243_neg_one_pow_not_cauchy <;> assumption

#print axioms recovered_5

lemma recovered_6 {x : RealSequence} (hx : CauchySequence x) :
    BoundedSequence x := by
  first
  | exact _root_.cauchySequence_bounded
  | solve | apply _root_.cauchySequence_bounded <;> assumption

#print axioms recovered_6

lemma recovered_7 {x : RealSequence} :
    ConvergentSequence x → CauchySequence x := by
  first
  | exact _root_.convergentSequence_cauchySequence
  | solve | apply _root_.convergentSequence_cauchySequence <;> assumption

#print axioms recovered_7

lemma recovered_8 {x : RealSequence} :
    CauchySequence x → ConvergentSequence x := by
  first
  | exact _root_.cauchySequence_convergentSequence
  | solve | apply _root_.cauchySequence_convergentSequence <;> assumption

#print axioms recovered_8

theorem recovered_9 (x : RealSequence) :
    CauchySequence x ↔ ConvergentSequence x := by
  first
  | exact _root_.cauchySequence_iff_convergentSequence
  | solve | apply _root_.cauchySequence_iff_convergentSequence <;> assumption

#print axioms recovered_9
end Section04
end Chap02



end Recovery_F_15dd8f69c2bd9bf9fb875d72

import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap02.section04
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap02.section03
import ReasLib.Algebra.Order.Ring.Abs
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_15dd8f69c2bd9bf9fb875d72




section Chap02
section Section04

                                                                             
                                                                           
                     

def recovered_0 (x : RealSequence) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, ∀ ⦃n k : ℕ⦄, M ≤ n → M ≤ k → |x n - x k| < ε

                                                                             
                                               

example : @recovered_0 = (by first | exact @_root_.CauchySequence | (apply _root_.CauchySequence <;> assumption) | (intros; apply _root_.CauchySequence <;> assumption)) := rfl
#print axioms recovered_0
abbrev CauchySequence (x : RealSequence) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, ∀ ⦃n k : ℕ⦄, M ≤ n → M ≤ k → |x n - x k| < ε

                                                                             
                                               

lemma recovered_1 (x : RealSequence) :
    CauchySequence x ↔ CauchySeq x := by
  first
  | exact _root_.cauchySequence_iff_cauchySeq
  | exact _root_.cauchySequence_iff_cauchySeq (x := x)
  | solve | apply _root_.cauchySequence_iff_cauchySeq <;> assumption
  | solve | symm; apply _root_.cauchySequence_iff_cauchySeq <;> assumption

#print axioms recovered_1
alias «cauchySequence_iff_cauchySeq» := recovered_1

lemma recovered_2 :
    CauchySequence (fun n : ℕ => (1 : ℝ) / (n.succ)) := by
  first
  | exact _root_.example_242_one_div_nat_cauchy
  | solve | apply _root_.example_242_one_div_nat_cauchy <;> assumption
  | solve | symm; apply _root_.example_242_one_div_nat_cauchy <;> assumption

#print axioms recovered_2
alias «example_242_one_div_nat_cauchy» := recovered_2

lemma recovered_3 (m : ℕ) :
    (-1 : ℝ) ^ (2 * m) = 1 ∧ (-1 : ℝ) ^ (2 * m + 1) = -1 := by
  have hneg1sq : (-1 : ℝ) ^ 2 = (1 : ℝ) := by norm_num
  have h_even : (-1 : ℝ) ^ (2 * m) = 1 := by
    simp [pow_mul, hneg1sq]
  have h_odd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
    calc
      (-1 : ℝ) ^ (2 * m + 1) = (-1 : ℝ) ^ (2 * m) * (-1) := by
        simp [pow_succ]
      _ = -1 := by
        simp [h_even]
  exact ⟨h_even, h_odd⟩
#print axioms recovered_3
alias «neg_one_pow_even_odd» := recovered_3

lemma recovered_4 (m : ℕ) :
    |(-1 : ℝ) ^ (2 * m) - (-1 : ℝ) ^ (2 * m + 1)| = 2 := by
  first
  | exact _root_.abs_neg_one_pow_sub_pow_succ
  | exact _root_.abs_neg_one_pow_sub_pow_succ (m := m)
  | solve | apply _root_.abs_neg_one_pow_sub_pow_succ <;> assumption
  | solve | symm; apply _root_.abs_neg_one_pow_sub_pow_succ <;> assumption

#print axioms recovered_4
alias «neg_one_pow_consecutive_abs» := recovered_4

lemma recovered_5 :
    ¬ CauchySequence (fun n : ℕ => (-1 : ℝ) ^ n.succ) := by
  first
  | exact _root_.example_243_neg_one_pow_not_cauchy
  | solve | apply _root_.example_243_neg_one_pow_not_cauchy <;> assumption
  | solve | symm; apply _root_.example_243_neg_one_pow_not_cauchy <;> assumption

#print axioms recovered_5
alias «example_243_neg_one_pow_not_cauchy» := recovered_5

lemma recovered_6 {x : RealSequence} (hx : CauchySequence x) :
    BoundedSequence x := by
  classical
  obtain ⟨M, hM⟩ := hx 1 (by norm_num)
  have htail : ∀ ⦃n⦄, M ≤ n → |x n| ≤ |x M| + 1 := by
    intro n hn
    have hdiff : |x n - x M| < 1 := hM hn le_rfl
    have htriangle : |(x n - x M) + x M| ≤ |x n - x M| + |x M| := by
      simpa using (abs_add_le (x n - x M) (x M))
    have hdiff_le : |x n - x M| ≤ 1 := le_of_lt hdiff
    calc
      |x n| = |(x n - x M) + x M| := by ring_nf
      _ ≤ |x n - x M| + |x M| := htriangle
      _ ≤ |x M| + 1 := by nlinarith
  have hne : (Finset.range (M + 1)).Nonempty := ⟨0, by simp⟩
  let B :=
    max (|x M| + 1) ((Finset.range (M + 1)).sup' hne (fun n => |x n|))
  refine ⟨B, ?_⟩
  intro n
  by_cases hlt : n < M
  · have hn_mem : n ∈ Finset.range (M + 1) := by
      exact Finset.mem_range.mpr (lt_of_lt_of_le hlt (Nat.le_succ _))
    have hprefix :
        |x n| ≤ (Finset.range (M + 1)).sup' hne (fun m => |x m|) :=
      by
        classical
        simpa using
          ((Finset.le_sup' (s := Finset.range (M + 1)) (f := fun m => |x m|)
              (b := n)) hn_mem)
    have : |x n| ≤
        max (|x M| + 1) ((Finset.range (M + 1)).sup' hne (fun n => |x n|)) :=
      le_max_of_le_right hprefix
    simpa [B] using this
  · have hge : M ≤ n := le_of_not_gt hlt
    have htail' : |x n| ≤ |x M| + 1 := htail hge
    have : |x n| ≤
        max (|x M| + 1) ((Finset.range (M + 1)).sup' hne (fun n => |x n|)) :=
      le_trans htail' (le_max_left _ _)
    simpa [B] using this
#print axioms recovered_6
alias «cauchySequence_bounded» := recovered_6

lemma recovered_7 {x : RealSequence} :
    ConvergentSequence x → CauchySequence x := by
  intro hx
  rcases hx with ⟨l, hl⟩
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  rcases hl (ε / 2) hε2 with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro n k hn hk
  have hn' := hM n hn
  have hk' := hM k hk
  have htriangle :
      |x n - x k| ≤ |x n - l| + |x k - l| := by
    calc
      |x n - x k| = |(x n - l) + (l - x k)| := by ring_nf
      _ ≤ |x n - l| + |l - x k| := by
        simpa using (abs_add_le (x n - l) (l - x k))
      _ = |x n - l| + |x k - l| := by
        simp [abs_sub_comm]
  have hsum : |x n - l| + |x k - l| < ε := by nlinarith
  exact lt_of_le_of_lt htriangle hsum
#print axioms recovered_7
alias «convergentSequence_cauchySequence» := recovered_7

lemma recovered_8 {x : RealSequence} :
    CauchySequence x → ConvergentSequence x := by
  intro hx
  have hcx : CauchySeq x := (cauchySequence_iff_cauchySeq x).1 hx
  rcases cauchySeq_tendsto_of_complete hcx with ⟨l, hl⟩
  exact ⟨l, (convergesTo_iff_tendsto x l).2 hl⟩
#print axioms recovered_8
alias «cauchySequence_convergentSequence» := recovered_8

theorem recovered_9 (x : RealSequence) :
    CauchySequence x ↔ ConvergentSequence x := by
  constructor
  · exact cauchySequence_convergentSequence
  · exact convergentSequence_cauchySequence
#print axioms recovered_9
alias «cauchySequence_iff_convergentSequence» := recovered_9
end Section04
end Chap02



end Recovery_F_15dd8f69c2bd9bf9fb875d72

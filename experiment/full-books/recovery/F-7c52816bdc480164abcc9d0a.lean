import Lean
import Mathlib
import Analysis2_Tao_2022.Chap01.section01_part2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_7c52816bdc480164abcc9d0a




section Chap01
section Section01

/-  Proposition 1.9 (prop:1.9): the sequence `(1/n)_{n≥1}` viewed as a map
`ℕ → [0,1]`. -/

noncomputable def recovered_0 :
    ℕ → {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1} :=
  fun n =>
    if h : n = 0 then
      ⟨1, (zero_mem_Icc_zero_one_and_one_mem_Icc_zero_one).2⟩
    else
      ⟨(1 : ℝ) / (n : ℝ), one_div_mem_Icc_zero_one_of_nat_pos n h⟩

/-  Proposition 1.9 (prop:1.9): the point `1` in the closed unit interval. -/

example : @recovered_0 = @_root_.oneOverNatSeqInUnitInterval := rfl
#print axioms recovered_0

def recovered_1 : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1} :=
  ⟨1, (zero_mem_Icc_zero_one_and_one_mem_Icc_zero_one).2⟩

/-  Proposition 1.9 (prop:1.9): the point `0` in the closed unit interval. -/

example : @recovered_1 = @_root_.unitIntervalOne := rfl
#print axioms recovered_1

def recovered_2 : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1} :=
  ⟨0, (zero_mem_Icc_zero_one_and_one_mem_Icc_zero_one).1⟩

/-  Proposition 1.9 (prop:1.9): explicit values of `swapEndpointsOnUnitInterval`. -/

example : @recovered_2 = @_root_.unitIntervalZero := rfl
#print axioms recovered_2

lemma recovered_3 :
    (swapEndpointsOnUnitInterval unitIntervalOne = unitIntervalZero) ∧
    (swapEndpointsOnUnitInterval unitIntervalZero = unitIntervalOne) ∧
    (∀ x : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1},
      ((x : ℝ) ≠ 0) → ((x : ℝ) ≠ 1) → swapEndpointsOnUnitInterval x = x) := by
  first
  | exact _root_.swapEndpointsOnUnitInterval_apply_simp
  | solve | apply _root_.swapEndpointsOnUnitInterval_apply_simp <;> assumption

#print axioms recovered_3

lemma recovered_4 :
    (∀ n, ((oneOverNatSeqInUnitInterval (Nat.succ n) :
      {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1}) : ℝ) =
        (1 : ℝ) / (Nat.succ n : ℝ)) ∧
    (∀ n ≥ 2,
      ((oneOverNatSeqInUnitInterval n :
        {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1}) : ℝ) ≠ 0 ∧
      ((oneOverNatSeqInUnitInterval n :
        {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1}) : ℝ) ≠ 1) := by
  first
  | exact _root_.oneOverNatSeqInUnitInterval_coe_succ_and_interior
  | solve | apply _root_.oneOverNatSeqInUnitInterval_coe_succ_and_interior <;> assumption

#print axioms recovered_4

lemma recovered_5 :
    ∀ n ≥ 2,
      swapEndpointsMetric (oneOverNatSeqInUnitInterval n) unitIntervalOne =
        (1 : ℝ) / (n : ℝ) := by
  first
  | exact _root_.swapEndpointsMetric_oneOverNatSeq_unitIntervalOne
  | solve | apply _root_.swapEndpointsMetric_oneOverNatSeq_unitIntervalOne <;> assumption

#print axioms recovered_5

theorem recovered_6 :
    SeqConvergesFromWith (d := swapEndpointsMetric)
      oneOverNatSeqInUnitInterval 1 unitIntervalOne := by
  first
  | exact _root_.oneOverNat_converges_to_one_swapEndpointsMetric
  | solve | apply _root_.oneOverNat_converges_to_one_swapEndpointsMetric <;> assumption

#print axioms recovered_6

lemma recovered_7 {X : Type*} [MetricSpace X]
    (a b c d : X) :
    |dist a b - dist c d| ≤ dist a c + dist b d := by
  first
  | exact _root_.helperForProposition_1_10_abs_dist_dist_le
  | solve | apply _root_.helperForProposition_1_10_abs_dist_dist_le <;> assumption

#print axioms recovered_7

lemma recovered_8 {P Q : ℕ → Prop} {N1 N2 : ℕ}
    (hP : ∀ n ≥ N1, P n) (hQ : ∀ n ≥ N2, Q n) :
    ∀ n ≥ max N1 N2, P n ∧ Q n := by
  first
  | exact _root_.helperForProposition_1_10_max_index_eventually
  | solve | apply _root_.helperForProposition_1_10_max_index_eventually <;> assumption

#print axioms recovered_8

theorem recovered_9 {X : Type*} [MetricSpace X]
    (x y : ℕ → X) (x0 y0 : X) :
    SeqConvergesFromWith (d := dist) x 1 x0 →
      SeqConvergesFromWith (d := dist) y 1 y0 →
      RealSeqConvergesFrom (fun n => dist (x n) (y n)) 1 (dist x0 y0) := by
  first
  | exact _root_.dist_seq_converges_of_converges
  | solve | apply _root_.dist_seq_converges_of_converges <;> assumption

#print axioms recovered_9

theorem recovered_10
    (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → ℝ) :
    l2Distance n x y ≤ taxicabMetric n x y ∧
      taxicabMetric n x y ≤ Real.sqrt (n : ℝ) * l2Distance n x y := by
  first
  | exact _root_.l2Distance_le_l1Distance_le_sqrt_n_l2Distance_prop
  | solve | apply _root_.l2Distance_le_l1Distance_le_sqrt_n_l2Distance_prop <;> assumption

#print axioms recovered_10

theorem recovered_11
    (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → ℝ) :
    (1 / Real.sqrt (n : ℝ)) * l2Distance n x y ≤ supNormMetric n x y ∧
      supNormMetric n x y ≤ l2Distance n x y := by
  first
  | exact _root_.one_div_sqrt_n_l2Distance_le_supNormMetric_le_l2Distance_prop
  | solve | apply _root_.one_div_sqrt_n_l2Distance_le_supNormMetric_le_l2Distance_prop <;> assumption

#print axioms recovered_11

theorem recovered_12
    (n : ℕ) (hn : 1 ≤ n) (x : ℕ → Fin n → ℝ) (x0 : Fin n → ℝ) :
    SeqConvergesFromWith (taxicabMetric n) x 1 x0 ↔
      (SeqConvergesFromWith (l2Distance n) x 1 x0 ∧
        SeqConvergesFromWith (supNormMetric n) x 1 x0) := by
  first
  | exact _root_.l1_l2_linf_convergence_equiv_Rn_metrics
  | solve | apply _root_.l1_l2_linf_convergence_equiv_Rn_metrics <;> assumption

#print axioms recovered_12
end Section01
end Chap01



end Recovery_F_7c52816bdc480164abcc9d0a

import Lean
import Mathlib
import Analysis2_Tao_2022.Chap01.section04_part1
import ReasLib.Analysis.MetricSpace.Completion
import ReasLib.Analysis.MetricSpace.Sequence
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2c11bcdec8d7287f8204689e



section Chap01
section Section04

open Filter

                                                                                                 
                                                                                              
                                                                                              
                                        

def recovered_0 {X : Type*} [MetricSpace X] (x : Nat -> X) (m : Nat) (y : Nat -> X) : Prop :=
  Exists fun n : Nat -> Nat =>
    And (StrictMono n) (And (forall j, m <= n j) (y = fun j => x (n j)))

                                                                                             
                                                                                              
                                               
                                                                                    

example : @recovered_0 = (by first | exact @_root_.IsSubsequenceFrom | (apply _root_.IsSubsequenceFrom <;> assumption) | (intros; apply _root_.IsSubsequenceFrom <;> assumption)) := rfl
#print axioms recovered_0
abbrev IsSubsequenceFrom {X : Type*} [MetricSpace X] (x : Nat -> X) (m : Nat) (y : Nat -> X) : Prop :=
  Exists fun n : Nat -> Nat =>
    And (StrictMono n) (And (forall j, m <= n j) (y = fun j => x (n j)))

                                                                                             
                                                                                              
                                               
                                                                                    

lemma recovered_1 {X : Type*} [MetricSpace X] (x : ℕ → X) {x0 : X}
    (hx : Tendsto x atTop (nhds x0)) {n : ℕ → ℕ} (hn : StrictMono n) :
    Tendsto (fun j => x (n j)) atTop (nhds x0) := by
  first
  | exact _root_.tendsto_subseq_of_tendsto
  | exact _root_.tendsto_subseq_of_tendsto (X := X) (x := x) (x0 := x0) (hx := hx) (n := n) (hn := hn)
  | solve | apply _root_.tendsto_subseq_of_tendsto <;> assumption
  | solve | symm; apply _root_.tendsto_subseq_of_tendsto <;> assumption

#print axioms recovered_1
alias «tendsto_subseq_of_tendsto» := recovered_1

def recovered_2 {X : Type*} [MetricSpace X] (x : Nat → X) (m : Nat) (L : X) : Prop :=
  ∀ N ≥ m, ∀ ε > 0, ∃ n ≥ N, dist (x n) L ≤ ε

                                                                                                   

example : @recovered_2 = (by first | exact @_root_.IsLimitPointSeqFrom | (apply _root_.IsLimitPointSeqFrom <;> assumption) | (intros; apply _root_.IsLimitPointSeqFrom <;> assumption)) := rfl
#print axioms recovered_2
abbrev IsLimitPointSeqFrom {X : Type*} [MetricSpace X] (x : Nat → X) (m : Nat) (L : X) : Prop :=
  ∀ N ≥ m, ∀ ε > 0, ∃ n ≥ N, dist (x n) L ≤ ε

                                                                                                   

lemma recovered_3 {X : Type*} [MetricSpace X] (x : Nat → X) (m : Nat) (L : X) :
    IsLimitPointSeqFrom x m L ↔ ∀ N ≥ m, ∀ ε > 0, ∃ n ≥ N, dist (x n) L ≤ ε := by
  first
  | exact _root_.isLimitPointSeqFrom_iff
  | exact _root_.isLimitPointSeqFrom_iff (X := X) (x := x) (m := m) (L := L)
  | solve | apply _root_.isLimitPointSeqFrom_iff <;> assumption
  | solve | symm; apply _root_.isLimitPointSeqFrom_iff <;> assumption

#print axioms recovered_3
alias «isLimitPointSeqFrom_iff» := recovered_3

def recovered_4 {X : Type*} [MetricSpace X] (x : Nat → X) (m : Nat) : Prop :=
  ∀ ε > 0, ∃ N ≥ m, ∀ j ≥ N, ∀ k ≥ N, dist (x j) (x k) < ε

                                                                                 

example : @recovered_4 = (by first | exact @_root_.IsCauchySeqFrom | (apply _root_.IsCauchySeqFrom <;> assumption) | (intros; apply _root_.IsCauchySeqFrom <;> assumption)) := rfl
#print axioms recovered_4
abbrev IsCauchySeqFrom {X : Type*} [MetricSpace X] (x : Nat → X) (m : Nat) : Prop :=
  ∀ ε > 0, ∃ N ≥ m, ∀ j ≥ N, ∀ k ≥ N, dist (x j) (x k) < ε

                                                                                 

lemma recovered_5 {X : Type*} [MetricSpace X] (x : ℕ → X) (m : ℕ) :
    IsCauchySeqFrom x m → CauchySeq (fun n => x (n + m)) := by
  first
  | exact _root_.isCauchySeqFrom_imp_cauchySeq_tail
  | exact _root_.isCauchySeqFrom_imp_cauchySeq_tail (X := X) (x := x) (m := m)
  | solve | apply _root_.isCauchySeqFrom_imp_cauchySeq_tail <;> assumption
  | solve | symm; apply _root_.isCauchySeqFrom_imp_cauchySeq_tail <;> assumption

#print axioms recovered_5
alias «isCauchySeqFrom_imp_cauchySeq_tail» := recovered_5

lemma recovered_6 {X : Type*} [MetricSpace X] (x : ℕ → X) (m : ℕ) :
    CauchySeq (fun n => x (n + m)) → IsCauchySeqFrom x m := by
  first
  | exact _root_.cauchySeq_tail_imp_isCauchySeqFrom
  | exact _root_.cauchySeq_tail_imp_isCauchySeqFrom (X := X) (x := x) (m := m)
  | solve | apply _root_.cauchySeq_tail_imp_isCauchySeqFrom <;> assumption
  | solve | symm; apply _root_.cauchySeq_tail_imp_isCauchySeqFrom <;> assumption

#print axioms recovered_6
alias «cauchySeq_tail_imp_isCauchySeqFrom» := recovered_6

lemma recovered_7 {X : Type*} [MetricSpace X] (x : Nat → X) (m : Nat) :
    IsCauchySeqFrom x m ↔ CauchySeq (fun n => x (n + m)) := by
  first
  | exact _root_.isCauchySeqFrom_iff_cauchySeq_tail
  | exact _root_.isCauchySeqFrom_iff_cauchySeq_tail (X := X) (x := x) (m := m)
  | solve | apply _root_.isCauchySeqFrom_iff_cauchySeq_tail <;> assumption
  | solve | symm; apply _root_.isCauchySeqFrom_iff_cauchySeq_tail <;> assumption

#print axioms recovered_7
alias «isCauchySeqFrom_iff_cauchySeq_tail» := recovered_7

lemma recovered_8 (k : ℕ) : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by
  have hk : (0 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (Nat.zero_le k)
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by
    linarith
  exact (one_div_pos).2 hpos
#print axioms recovered_8
alias «helperForProposition_1_19_one_div_pos» := recovered_8

lemma recovered_9 {X : Type*} [MetricSpace X] (x : ℕ → X) (m : ℕ)
    (L : X) (h : ∀ ε > 0, ∀ N ≥ m, ∃ n ≥ N, dist (x n) L < ε) :
    ∀ ε > 0, ∀ N, ∃ n ≥ N, dist (x n) L < ε := by
  intro ε hε N
  have hNm : m ≤ max N m := Nat.le_max_right _ _
  have hNmax : N ≤ max N m := Nat.le_max_left _ _
  rcases h ε hε (max N m) hNm with ⟨n, hn, hdist⟩
  exact ⟨n, le_trans hNmax hn, hdist⟩
#print axioms recovered_9
alias «helperForProposition_1_19_extend_tail» := recovered_9

lemma recovered_10 (f : ℕ → ℝ) (hf0 : ∀ k, 0 ≤ f k)
    (hf : ∀ k, f k ≤ (1 : ℝ) / ((k : ℝ) + 1)) : Tendsto f atTop (nhds 0) := by
  have hlimit :
      Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact squeeze_zero hf0 hf hlimit
#print axioms recovered_10
alias «helperForProposition_1_19_tendsto_of_one_div_bound» := recovered_10

lemma recovered_11 {X : Type*} [MetricSpace X] (x : ℕ → X) (m : ℕ)
    (L : X) :
    (∀ ε > 0, ∀ N ≥ m, ∃ n ≥ N, dist (x n) L < ε) ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ m ≤ n 0 ∧
        Tendsto (fun j => dist (x (n j)) L) atTop (nhds 0) := by
  first
  | exact _root_.limitPointSeqFrom_iff_subseq_tendsto
  | exact _root_.limitPointSeqFrom_iff_subseq_tendsto (X := X) (x := x) (m := m) (L := L)
  | solve | apply _root_.limitPointSeqFrom_iff_subseq_tendsto <;> assumption
  | solve | symm; apply _root_.limitPointSeqFrom_iff_subseq_tendsto <;> assumption

#print axioms recovered_11
alias «limitPointSeqFrom_iff_subseq_tendsto» := recovered_11

lemma recovered_12 {X : Type*} [MetricSpace X] (x : ℕ → X)
    (m : ℕ) (x0 : X) {N0 j : ℕ} {r : ℝ}
    (h : ∀ n ≥ N0, dist (x (n + m)) x0 < r) (hj : N0 + m ≤ j) :
    dist (x j) x0 < r := by
  have hjN0 : N0 ≤ j - m := Nat.le_sub_of_add_le hj
  have hmj : m ≤ j := le_trans (Nat.le_add_left m N0) hj
  have hjdist' : dist (x ((j - m) + m)) x0 < r := h (j - m) hjN0
  have hjs : j - m + m = j := Nat.sub_add_cancel hmj
  simpa [hjs] using hjdist'
#print axioms recovered_12
alias «helperForLemma_1_3_dist_lt_of_tail_dist_lt» := recovered_12

lemma recovered_13 {X : Type*} [MetricSpace X] (x : ℕ → X) (m : ℕ) {x0 : X}
    (hx : Tendsto (fun n => x (n + m)) atTop (nhds x0)) : IsCauchySeqFrom x m := by
  first
  | exact _root_.convergentSeqFrom_isCauchy
  | exact _root_.convergentSeqFrom_isCauchy (X := X) (x := x) (m := m) (x0 := x0) (hx := hx)
  | solve | apply _root_.convergentSeqFrom_isCauchy <;> assumption
  | solve | symm; apply _root_.convergentSeqFrom_isCauchy <;> assumption

#print axioms recovered_13
alias «convergentSeqFrom_isCauchy» := recovered_13

lemma recovered_14 {n : ℕ → ℕ} (hn : StrictMono n) (N : ℕ) :
    ∃ J, ∀ j ≥ J, N ≤ n j := by
  have htendsto : Tendsto n atTop atTop := StrictMono.tendsto_atTop hn
  rcases (tendsto_atTop_atTop.1 htendsto N) with ⟨J, hJ⟩
  refine ⟨J, ?_⟩
  intro j hj
  exact hJ j hj
#print axioms recovered_14
alias «helperForLemma_1_4_eventually_ge_subseqIndex» := recovered_14

lemma recovered_15 {X : Type*} [MetricSpace X] (x : ℕ → X)
    {x0 : X} {n : ℕ → ℕ} (hn : StrictMono n)
    (hsub : Tendsto (fun j => x (n j)) atTop (nhds x0)) {N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ j, N ≤ n j ∧ dist (x (n j)) x0 < ε := by
  have hconv : ∀ ε > 0, ∃ J, ∀ j ≥ J, dist (x (n j)) x0 < ε :=
    Metric.tendsto_atTop.1 hsub
  rcases hconv ε hε with ⟨J0, hJ0⟩
  rcases helperForLemma_1_4_eventually_ge_subseqIndex hn N with ⟨J1, hJ1⟩
  let J := max J0 J1
  refine ⟨J, ?_, ?_⟩
  · have hJ1' : J1 ≤ J := Nat.le_max_right _ _
    exact hJ1 J hJ1'
  · have hJ0' : J0 ≤ J := Nat.le_max_left _ _
    exact hJ0 J hJ0'
#print axioms recovered_15
alias «helperForLemma_1_4_choose_subseqIndex_close» := recovered_15

lemma recovered_16 {X : Type*} [MetricSpace X] (x : ℕ → X)
    (m : ℕ) {x0 : X} (hx : IsCauchySeqFrom x m) {n : ℕ → ℕ} (hn : StrictMono n)
    (hnm : ∀ j, m ≤ n j) (hsub : Tendsto (fun j => x (n j)) atTop (nhds x0)) :
    Tendsto (fun k => x (k + m)) atTop (nhds x0) := by
  first
  | exact _root_.tendsto_of_cauchySeqFrom_of_subseq_tendsto
  | exact _root_.tendsto_of_cauchySeqFrom_of_subseq_tendsto (X := X) (x := x) (m := m) (x0 := x0) (hx := hx) (n := n) (hn := hn) (hnm := hnm) (hsub := hsub)
  | solve | apply _root_.tendsto_of_cauchySeqFrom_of_subseq_tendsto <;> assumption
  | solve | symm; apply _root_.tendsto_of_cauchySeqFrom_of_subseq_tendsto <;> assumption

#print axioms recovered_16
alias «tendsto_of_cauchySeqFrom_of_subseq_tendsto» := recovered_16

lemma recovered_17 {n : ℕ → ℕ} (hn : StrictMono n) {N j : ℕ}
    (hNj : N ≤ j) : N ≤ n j := by
  have hj : j ≤ n j := hn.id_le j
  exact le_trans hNj hj
#print axioms recovered_17
alias «helperForLemma_1_5_le_apply_of_le» := recovered_17

lemma recovered_18 {X : Type*} [MetricSpace X] (x : ℕ → X) (m : ℕ) (y : ℕ → X)
    (hx : IsCauchySeqFrom x m) (hsub : IsSubsequenceFrom x m y) :
    IsCauchySeqFrom y 0 := by
  first
  | exact _root_.cauchySeqFrom_subseq
  | exact _root_.cauchySeqFrom_subseq (X := X) (x := x) (m := m) (y := y) (hx := hx) (hsub := hsub)
  | solve | apply _root_.cauchySeqFrom_subseq <;> assumption
  | solve | symm; apply _root_.cauchySeqFrom_subseq <;> assumption

#print axioms recovered_18
alias «cauchySeqFrom_subseq» := recovered_18

def recovered_19 (X : Type*) [MetricSpace X] : Prop :=
  ∀ x : ℕ → X, CauchySeq x → ∃ L : X, Tendsto x atTop (nhds L)

                                                                                              

example : @recovered_19 = (by first | exact @_root_.IsCompleteMetricSpace | (apply _root_.IsCompleteMetricSpace <;> assumption) | (intros; apply _root_.IsCompleteMetricSpace <;> assumption)) := rfl
#print axioms recovered_19
abbrev IsCompleteMetricSpace (X : Type*) [MetricSpace X] : Prop :=
  ∀ x : ℕ → X, CauchySeq x → ∃ L : X, Tendsto x atTop (nhds L)

                                                                                              

theorem recovered_20 (X : Type*) [MetricSpace X] :
    IsCompleteMetricSpace X ↔ CompleteSpace X := by
  first
  | exact _root_.isCompleteMetricSpace_iff_completeSpace
  | exact _root_.isCompleteMetricSpace_iff_completeSpace (X := X)
  | solve | apply _root_.isCompleteMetricSpace_iff_completeSpace <;> assumption
  | solve | symm; apply _root_.isCompleteMetricSpace_iff_completeSpace <;> assumption

#print axioms recovered_20
alias «isCompleteMetricSpace_iff_completeSpace» := recovered_20

theorem recovered_21 {X : Type*} [MetricSpace X] {Y : Set X} :
    (CompleteSpace Y → IsClosed Y) ∧ (CompleteSpace X → IsClosed Y → CompleteSpace Y) := by
  first
  | exact _root_.completeSpace_subtype_closed
  | exact _root_.completeSpace_subtype_closed (X := X) (Y := Y)
  | solve | apply _root_.completeSpace_subtype_closed <;> assumption
  | solve | symm; apply _root_.completeSpace_subtype_closed <;> assumption

#print axioms recovered_21
alias «completeSpace_subtype_closed» := recovered_21

lemma recovered_22 {X : Type*} [MetricSpace X] (x : ℕ → X)
    (m : ℕ) (L : X) (hL : ∀ ε > 0, ∀ N ≥ m, ∃ n ≥ N, dist (x n) L < ε) :
    ∀ ε > 0, ∃ n ≥ m, dist (x n) L < ε := by
  intro ε hε
  rcases hL ε hε m (le_rfl) with ⟨n, hn, hdist⟩
  exact ⟨n, hn, hdist⟩
#print axioms recovered_22
alias «helperForProposition_1_21_exists_index_ge_m» := recovered_22

lemma recovered_23 {X : Type*} (x : ℕ → X) (m n : ℕ) (hn : n ≥ m) :
    x n ∈ {a | ∃ n ≥ m, a = x n} := by
  exact ⟨n, hn, rfl⟩
#print axioms recovered_23
alias «helperForProposition_1_21_mem_tail_set» := recovered_23

lemma recovered_24 {X : Type*} [MetricSpace X] (x : ℕ → X) (m : ℕ) (L : X)
    (hL : ∀ ε > 0, ∀ N ≥ m, ∃ n ≥ N, dist (x n) L < ε) :
    ∀ ε > 0, ∃ a ∈ {a | ∃ n ≥ m, a = x n}, dist a L < ε := by
  first
  | exact _root_.limitPointSeqFrom_adherent_point
  | exact _root_.limitPointSeqFrom_adherent_point (X := X) (x := x) (m := m) (L := L) (hL := hL)
  | solve | apply _root_.limitPointSeqFrom_adherent_point <;> assumption
  | solve | symm; apply _root_.limitPointSeqFrom_adherent_point <;> assumption

#print axioms recovered_24
alias «limitPointSeqFrom_adherent_point» := recovered_24

theorem recovered_25 {X : Type*} [MetricSpace X] (x : ℕ → X) {x0 y0 : X}
    (hx : CauchySeq x) (hx' : Tendsto x atTop (nhds x0))
    (hy' : Tendsto x atTop (nhds y0)) :
    x0 = y0 := by
  first
  | exact _root_.cauchySeq_limit_unique
  | exact _root_.cauchySeq_limit_unique (X := X) (x := x) (x0 := x0) (y0 := y0) (hx := hx) (hx' := hx') (hy' := hy')
  | solve | apply _root_.cauchySeq_limit_unique <;> assumption
  | solve | symm; apply _root_.cauchySeq_limit_unique <;> assumption

#print axioms recovered_25
alias «cauchySeq_limit_unique» := recovered_25

lemma recovered_26 {X : Type*} [MetricSpace X] (x : ℕ → X) {x0 y0 : X}
    (hx : CauchySeq x) (hx' : Tendsto x atTop (nhds x0))
    (hy' : Tendsto x atTop (nhds y0)) :
    x0 = y0 := by
  first
  | exact _root_.cauchySeq_limit_unique
  | exact _root_.cauchySeq_limit_unique (X := X) (x := x) (x0 := x0) (y0 := y0) (hx := hx) (hx' := hx') (hy' := hy')
  | solve | apply _root_.cauchySeq_limit_unique <;> assumption
  | solve | symm; apply _root_.cauchySeq_limit_unique <;> assumption

#print axioms recovered_26
alias «cauchySeq_limit_unique'» := recovered_26

def recovered_27 (X : Type u) [MetricSpace X] : Type u :=
  { x : ℕ → X // CauchySeq x }

                                                                                             

example : @recovered_27 = (by first | exact @_root_.FormalLimit | (apply _root_.FormalLimit <;> assumption) | (intros; apply _root_.FormalLimit <;> assumption)) := rfl
#print axioms recovered_27
abbrev FormalLimit (X : Type u) [MetricSpace X] : Type u :=
  { x : ℕ → X // CauchySeq x }

                                                                                             

def recovered_28 (X : Type u) [MetricSpace X] (x y : FormalLimit X) : Prop :=
  Tendsto (fun n => dist (x.1 n) (y.1 n)) atTop (nhds 0)

                                                                             

example : @recovered_28 = (by first | exact @_root_.FormalLimitRel | (apply _root_.FormalLimitRel <;> assumption) | (intros; apply _root_.FormalLimitRel <;> assumption)) := rfl
#print axioms recovered_28
abbrev FormalLimitRel (X : Type u) [MetricSpace X] (x y : FormalLimit X) : Prop :=
  Tendsto (fun n => dist (x.1 n) (y.1 n)) atTop (nhds 0)

                                                                             

lemma recovered_29 (X : Type u) [MetricSpace X] (x : FormalLimit X) :
    FormalLimitRel (X := X) x x := by
  first
  | exact _root_.FormalLimitRel.refl
  | exact _root_.FormalLimitRel.refl (X := X) (x := x)
  | solve | apply _root_.FormalLimitRel.refl <;> assumption
  | solve | symm; apply _root_.FormalLimitRel.refl <;> assumption

#print axioms recovered_29
alias «helperForProposition_1_23_refl» := recovered_29

lemma recovered_30 (X : Type u) [MetricSpace X] (x y : FormalLimit X) :
    FormalLimitRel (X := X) x y → FormalLimitRel (X := X) y x := by
  first
  | exact _root_.FormalLimitRel.symm
  | exact _root_.FormalLimitRel.symm (X := X) (x := x) (y := y)
  | solve | apply _root_.FormalLimitRel.symm <;> assumption
  | solve | symm; apply _root_.FormalLimitRel.symm <;> assumption

#print axioms recovered_30
alias «helperForProposition_1_23_symm» := recovered_30

lemma recovered_31 (X : Type u) [MetricSpace X]
    (x y z : FormalLimit X) :
    FormalLimitRel (X := X) x y → FormalLimitRel (X := X) y z →
      FormalLimitRel (X := X) x z := by
  first
  | exact _root_.FormalLimitRel.trans
  | exact _root_.FormalLimitRel.trans (X := X) (x := x) (y := y) (z := z)
  | solve | apply _root_.FormalLimitRel.trans <;> assumption
  | solve | symm; apply _root_.FormalLimitRel.trans <;> assumption

#print axioms recovered_31
alias «helperForProposition_1_23_trans» := recovered_31

lemma recovered_32 (X : Type u) [MetricSpace X] :
    Equivalence (FormalLimitRel (X := X)) := by
  first
  | exact _root_.formalLimitRel_equivalence
  | exact _root_.formalLimitRel_equivalence (X := X)
  | solve | apply _root_.formalLimitRel_equivalence <;> assumption
  | solve | symm; apply _root_.formalLimitRel_equivalence <;> assumption

#print axioms recovered_32
alias «formalLimitRel_equivalence» := recovered_32

def recovered_33 (X : Type u) [MetricSpace X] : Setoid (FormalLimit X) :=
  { r := FormalLimitRel (X := X), iseqv := formalLimitRel_equivalence (X := X) }

                                                                                                     

example : @recovered_33 = (by first | exact @_root_.FormalLimitSetoid | (apply _root_.FormalLimitSetoid <;> assumption) | (intros; apply _root_.FormalLimitSetoid <;> assumption)) := rfl
#print axioms recovered_33
abbrev FormalLimitSetoid (X : Type u) [MetricSpace X] : Setoid (FormalLimit X) :=
  { r := FormalLimitRel (X := X), iseqv := formalLimitRel_equivalence (X := X) }

                                                                                                     

def recovered_34 (X : Type u) [MetricSpace X] : Type u :=
  Quotient (FormalLimitSetoid (X := X))

                                                                                             
                            

example : @recovered_34 = (by first | exact @_root_.CompletionViaFormalLimits | (apply _root_.CompletionViaFormalLimits <;> assumption) | (intros; apply _root_.CompletionViaFormalLimits <;> assumption)) := rfl
#print axioms recovered_34
abbrev CompletionViaFormalLimits (X : Type u) [MetricSpace X] : Type u :=
  Quotient (FormalLimitSetoid (X := X))

                                                                                             
                            

lemma recovered_35 (X : Type u) [MetricSpace X] (x y : FormalLimit X) :
    CauchySeq (fun n : ℕ => dist (x.1 n) (y.1 n)) := by
  first
  | exact _root_.FormalLimit.cauchySeq_dist
  | exact _root_.FormalLimit.cauchySeq_dist (X := X) (x := x) (y := y)
  | solve | apply _root_.FormalLimit.cauchySeq_dist <;> assumption
  | solve | symm; apply _root_.FormalLimit.cauchySeq_dist <;> assumption

#print axioms recovered_35
alias «helperForProposition_1_24_distSeq_cauchy» := recovered_35

noncomputable def recovered_36 (X : Type u) [MetricSpace X]
    (x y : FormalLimit X) : ℝ :=
  limUnder atTop (fun n : ℕ => dist (x.1 n) (y.1 n))

                                                                                            
             

example : @recovered_36 = (by first | exact @_root_.helperForProposition_1_24_formalLimitDist | (apply _root_.helperForProposition_1_24_formalLimitDist <;> assumption) | (intros; apply _root_.helperForProposition_1_24_formalLimitDist <;> assumption)) := rfl
#print axioms recovered_36
noncomputable abbrev helperForProposition_1_24_formalLimitDist (X : Type u) [MetricSpace X]
    (x y : FormalLimit X) : ℝ :=
  limUnder atTop (fun n : ℕ => dist (x.1 n) (y.1 n))

                                                                                            
             

lemma recovered_37 (X : Type u) [MetricSpace X]
    (x y : FormalLimit X) :
    Tendsto (fun n : ℕ => dist (x.1 n) (y.1 n)) atTop
      (nhds (helperForProposition_1_24_formalLimitDist (X := X) x y)) := by
  first
  | exact _root_.helperForProposition_1_24_formalLimitDist_tendsto
  | exact _root_.helperForProposition_1_24_formalLimitDist_tendsto (X := X) (x := x) (y := y)
  | solve | apply _root_.helperForProposition_1_24_formalLimitDist_tendsto <;> assumption
  | solve | symm; apply _root_.helperForProposition_1_24_formalLimitDist_tendsto <;> assumption

#print axioms recovered_37
alias «helperForProposition_1_24_formalLimitDist_tendsto» := recovered_37

lemma recovered_38 (X : Type u) [MetricSpace X]
    (x y x' y' : FormalLimit X) :
    FormalLimitRel (X := X) x x' → FormalLimitRel (X := X) y y' →
      helperForProposition_1_24_formalLimitDist (X := X) x y =
        helperForProposition_1_24_formalLimitDist (X := X) x' y' := by
  first
  | exact _root_.FormalLimit.dist_congr
  | exact _root_.FormalLimit.dist_congr (X := X) (x := x) (y := y) (x' := x') (y' := y')
  | solve | apply _root_.FormalLimit.dist_congr <;> assumption
  | solve | symm; apply _root_.FormalLimit.dist_congr <;> assumption

#print axioms recovered_38
alias «helperForProposition_1_24_formalLimitDist_congr» := recovered_38

noncomputable def recovered_39 (X : Type u) [MetricSpace X] :
    CompletionViaFormalLimits X → CompletionViaFormalLimits X → ℝ :=
  fun qx qy =>
    Quotient.liftOn₂ qx qy
      (fun x y => helperForProposition_1_24_formalLimitDist (X := X) x y)
      (helperForProposition_1_24_formalLimitDist_congr (X := X))

                                                                                                       

example : @recovered_39 = (by first | exact @_root_.completionViaFormalLimitsDist | (apply _root_.completionViaFormalLimitsDist <;> assumption) | (intros; apply _root_.completionViaFormalLimitsDist <;> assumption)) := rfl
#print axioms recovered_39
noncomputable abbrev completionViaFormalLimitsDist (X : Type u) [MetricSpace X] :
    CompletionViaFormalLimits X → CompletionViaFormalLimits X → ℝ :=
  fun qx qy =>
    Quotient.liftOn₂ qx qy
      (fun x y => helperForProposition_1_24_formalLimitDist (X := X) x y)
      (helperForProposition_1_24_formalLimitDist_congr (X := X))

                                                                                                       

lemma recovered_40 (X : Type u) [MetricSpace X]
    (x : FormalLimit X) :
    CauchySeq (fun n => (x.1 n : UniformSpace.Completion X)) := by
  simpa [Function.comp] using
    (UniformContinuous.comp_cauchySeq
      (UniformSpace.Completion.uniformContinuous_coe (α := X)) x.2)
#print axioms recovered_40
alias «helperForProposition_1_24_formalLimit_coe_cauchy» := recovered_40

noncomputable def recovered_41 (X : Type u)
    [MetricSpace X] (x : FormalLimit X) : UniformSpace.Completion X :=
  let hCauchy :
      CauchySeq (fun n => (x.1 n : UniformSpace.Completion X)) :=
    helperForProposition_1_24_formalLimit_coe_cauchy (X := X) x
  let _ : Nonempty (UniformSpace.Completion X) := hCauchy.1.nonempty
  limUnder atTop (fun n => (x.1 n : UniformSpace.Completion X))

                                                                                                  

example : @recovered_41 = (by first | exact @_root_.FormalLimit.toCompletion | (apply _root_.FormalLimit.toCompletion <;> assumption) | (intros; apply _root_.FormalLimit.toCompletion <;> assumption)) := rfl
#print axioms recovered_41
noncomputable abbrev helperForProposition_1_24_formalLimit_to_uniformCompletion (X : Type u)
    [MetricSpace X] (x : FormalLimit X) : UniformSpace.Completion X :=
  let hCauchy :
      CauchySeq (fun n => (x.1 n : UniformSpace.Completion X)) :=
    helperForProposition_1_24_formalLimit_coe_cauchy (X := X) x
  let _ : Nonempty (UniformSpace.Completion X) := hCauchy.1.nonempty
  limUnder atTop (fun n => (x.1 n : UniformSpace.Completion X))

                                                                                                  

lemma recovered_42 (X : Type u)
    [MetricSpace X] (x : FormalLimit X) :
    Tendsto (fun n => (x.1 n : UniformSpace.Completion X)) atTop
      (nhds (helperForProposition_1_24_formalLimit_to_uniformCompletion (X := X) x)) := by
  let hCauchy :
      CauchySeq (fun n => (x.1 n : UniformSpace.Completion X)) :=
    helperForProposition_1_24_formalLimit_coe_cauchy (X := X) x
  let _ : Nonempty (UniformSpace.Completion X) := hCauchy.1.nonempty
  have hlim :
      Tendsto (fun n => (x.1 n : UniformSpace.Completion X)) atTop
        (nhds (limUnder atTop (fun n => (x.1 n : UniformSpace.Completion X)))) :=
    CauchySeq.tendsto_limUnder hCauchy
  simpa [helperForProposition_1_24_formalLimit_to_uniformCompletion] using hlim
#print axioms recovered_42
alias «helperForProposition_1_24_formalLimit_to_uniformCompletion_tendsto» := recovered_42

lemma recovered_43 (X : Type u)
    [MetricSpace X] (x y : FormalLimit X) :
    FormalLimitRel (X := X) x y →
      helperForProposition_1_24_formalLimit_to_uniformCompletion (X := X) x =
        helperForProposition_1_24_formalLimit_to_uniformCompletion (X := X) y := by
  intro hxy
  have hx :
      Tendsto (fun n => (x.1 n : UniformSpace.Completion X)) atTop
        (nhds (helperForProposition_1_24_formalLimit_to_uniformCompletion (X := X) x)) :=
    helperForProposition_1_24_formalLimit_to_uniformCompletion_tendsto (X := X) x
  have hy :
      Tendsto (fun n => (y.1 n : UniformSpace.Completion X)) atTop
        (nhds (helperForProposition_1_24_formalLimit_to_uniformCompletion (X := X) y)) :=
    helperForProposition_1_24_formalLimit_to_uniformCompletion_tendsto (X := X) y
  have hdist :
      Tendsto
        (fun n => dist ((x.1 n : UniformSpace.Completion X)) (y.1 n)) atTop (nhds 0) := by
    simpa [FormalLimitRel, UniformSpace.Completion.dist_eq] using hxy
  have hy_to :
      Tendsto (fun n => (y.1 n : UniformSpace.Completion X)) atTop
        (nhds (helperForProposition_1_24_formalLimit_to_uniformCompletion (X := X) x)) :=
    tendsto_of_tendsto_of_dist hx hdist
  exact tendsto_nhds_unique hy_to hy
#print axioms recovered_43
alias «helperForProposition_1_24_formalLimit_to_uniformCompletion_congr» := recovered_43

noncomputable def recovered_44 (X : Type u)
    [MetricSpace X] :
    CompletionViaFormalLimits X → UniformSpace.Completion X :=
  Quotient.lift (helperForProposition_1_24_formalLimit_to_uniformCompletion (X := X))
    (helperForProposition_1_24_formalLimit_to_uniformCompletion_congr (X := X))

                                                                

example : @recovered_44 = (by first | exact @_root_.CompletionViaFormalLimits.toCompletion | (apply _root_.CompletionViaFormalLimits.toCompletion <;> assumption) | (intros; apply _root_.CompletionViaFormalLimits.toCompletion <;> assumption)) := rfl
#print axioms recovered_44
noncomputable abbrev helperForProposition_1_24_completion_to_uniformCompletion (X : Type u)
    [MetricSpace X] :
    CompletionViaFormalLimits X → UniformSpace.Completion X :=
  Quotient.lift (helperForProposition_1_24_formalLimit_to_uniformCompletion (X := X))
    (helperForProposition_1_24_formalLimit_to_uniformCompletion_congr (X := X))

                                                                

lemma recovered_45 :
    Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds (0 : ℝ)) := by
  exact tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one
#print axioms recovered_45
alias «helperForProposition_1_24_tendsto_pow_one_half» := recovered_45

lemma recovered_46 (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, (1 / 2 : ℝ) ^ n < ε := by
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds (0 : ℝ)) :=
    helperForProposition_1_24_tendsto_pow_one_half
  rcases (Metric.tendsto_atTop.1 hpow) ε hε with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  have hdist : dist ((1 / 2 : ℝ) ^ n) 0 < ε := hN n hn
  have hdist' : |(1 / 2 : ℝ) ^ n - 0| < ε := by
    simpa [Real.dist_eq] using hdist
  have habs : |(1 / 2 : ℝ) ^ n| < ε := by
    simpa using hdist'
  exact (abs_lt.1 habs).2
#print axioms recovered_46
alias «helperForProposition_1_24_pow_eventually_lt» := recovered_46

lemma recovered_47 (X : Type u)
    [MetricSpace X] :
    Function.Surjective (helperForProposition_1_24_completion_to_uniformCompletion (X := X)) := by
  classical
  intro z
  have hDense : DenseRange ((↑) : X → UniformSpace.Completion X) :=
    UniformSpace.Completion.denseRange_coe
  have hDense' :
      ∀ z : UniformSpace.Completion X, ∀ r > 0, ∃ y : X,
        dist z (y : UniformSpace.Completion X) < r :=
    (Metric.denseRange_iff).1 hDense
  let a : ℕ → X := fun n =>
    Classical.choose
      (hDense' z ((1 / 2 : ℝ) ^ n) (pow_pos one_half_pos n))
  have ha : ∀ n, dist z (a n : UniformSpace.Completion X) < (1 / 2 : ℝ) ^ n := by
    intro n
    exact Classical.choose_spec
      (hDense' z ((1 / 2 : ℝ) ^ n) (pow_pos one_half_pos n))
  have ha_cauchy : CauchySeq a := by
    refine (Metric.cauchySeq_iff).2 ?_
    intro ε hε
    have hε2 : 0 < ε / 2 := by
      linarith
    rcases helperForProposition_1_24_pow_eventually_lt (ε / 2) hε2 with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro m hm n hn
    have hm' : dist z (a m : UniformSpace.Completion X) < ε / 2 := by
      exact lt_trans (ha m) (hN m hm)
    have hn' : dist z (a n : UniformSpace.Completion X) < ε / 2 := by
      exact lt_trans (ha n) (hN n hn)
    have hle :
        dist (a m : UniformSpace.Completion X) (a n : UniformSpace.Completion X) ≤
          dist (a m : UniformSpace.Completion X) z + dist z (a n : UniformSpace.Completion X) := by
      exact dist_triangle (a m : UniformSpace.Completion X) z (a n : UniformSpace.Completion X)
    have hm'' : dist (a m : UniformSpace.Completion X) z < ε / 2 := by
      simpa [dist_comm] using hm'
    have hsum' :
        dist (a m : UniformSpace.Completion X) z + dist z (a n : UniformSpace.Completion X) <
          ε / 2 + ε / 2 := add_lt_add hm'' hn'
    have hsum :
        dist (a m : UniformSpace.Completion X) z + dist z (a n : UniformSpace.Completion X) < ε := by
      simpa [add_halves] using hsum'
    have hlt :
        dist (a m : UniformSpace.Completion X) (a n : UniformSpace.Completion X) < ε :=
      lt_of_le_of_lt hle hsum
    simpa [UniformSpace.Completion.dist_eq] using hlt
  let x : FormalLimit X := ⟨a, ha_cauchy⟩
  refine ⟨Quotient.mk (FormalLimitSetoid (X := X)) x, ?_⟩
  have hdist :
      Tendsto (fun n => dist (a n : UniformSpace.Completion X) z) atTop (nhds 0) := by
    have hnonneg : ∀ n, 0 ≤ dist (a n : UniformSpace.Completion X) z := by
      intro n
      exact dist_nonneg
    have hle : ∀ n, dist (a n : UniformSpace.Completion X) z ≤ (1 / 2 : ℝ) ^ n := by
      intro n
      exact le_of_lt (by simpa [dist_comm] using ha n)
    have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds (0 : ℝ)) :=
      helperForProposition_1_24_tendsto_pow_one_half
    exact squeeze_zero hnonneg hle hpow
  have hlimz :
      Tendsto (fun n => (a n : UniformSpace.Completion X)) atTop (nhds z) :=
    (tendsto_iff_dist_tendsto_zero).2 hdist
  have hlimUnder :
      Tendsto (fun n => (a n : UniformSpace.Completion X)) atTop
        (nhds (helperForProposition_1_24_formalLimit_to_uniformCompletion (X := X) x)) :=
    helperForProposition_1_24_formalLimit_to_uniformCompletion_tendsto (X := X) x
  have hEq :
      helperForProposition_1_24_formalLimit_to_uniformCompletion (X := X) x = z :=
    tendsto_nhds_unique hlimUnder hlimz
  simpa [helperForProposition_1_24_completion_to_uniformCompletion, hEq]
#print axioms recovered_47
alias «helperForProposition_1_24_completion_to_uniformCompletion_surjective» := recovered_47

lemma recovered_48 (X : Type u)
    [MetricSpace X] :
    Function.Injective (helperForProposition_1_24_completion_to_uniformCompletion (X := X)) := by
  intro qx qy hxy
  refine Quotient.inductionOn₂ qx qy ?_ hxy
  intro x y hxy
  have hxy' :
      helperForProposition_1_24_formalLimit_to_uniformCompletion (X := X) x =
        helperForProposition_1_24_formalLimit_to_uniformCompletion (X := X) y := by
    simpa [helperForProposition_1_24_completion_to_uniformCompletion] using hxy
  have hx :
      Tendsto (fun n => (x.1 n : UniformSpace.Completion X)) atTop
        (nhds (helperForProposition_1_24_formalLimit_to_uniformCompletion (X := X) x)) :=
    helperForProposition_1_24_formalLimit_to_uniformCompletion_tendsto (X := X) x
  have hy0 :
      Tendsto (fun n => (y.1 n : UniformSpace.Completion X)) atTop
        (nhds (helperForProposition_1_24_formalLimit_to_uniformCompletion (X := X) y)) :=
    helperForProposition_1_24_formalLimit_to_uniformCompletion_tendsto (X := X) y
  have hy :
      Tendsto (fun n => (y.1 n : UniformSpace.Completion X)) atTop
        (nhds (helperForProposition_1_24_formalLimit_to_uniformCompletion (X := X) x)) := by
    simpa [hxy'.symm] using hy0
  have hx0 :
      Tendsto
        (fun n =>
          dist ((x.1 n : UniformSpace.Completion X))
            (helperForProposition_1_24_formalLimit_to_uniformCompletion (X := X) x))
        atTop (nhds 0) :=
    (tendsto_iff_dist_tendsto_zero).1 hx
  have hy0' :
      Tendsto
        (fun n =>
          dist ((y.1 n : UniformSpace.Completion X))
            (helperForProposition_1_24_formalLimit_to_uniformCompletion (X := X) x))
        atTop (nhds 0) :=
    (tendsto_iff_dist_tendsto_zero).1 hy
  have hsum :
      Tendsto
        (fun n =>
          dist ((x.1 n : UniformSpace.Completion X))
              (helperForProposition_1_24_formalLimit_to_uniformCompletion (X := X) x) +
            dist ((y.1 n : UniformSpace.Completion X))
              (helperForProposition_1_24_formalLimit_to_uniformCompletion (X := X) x))
        atTop (nhds 0) := by
    simpa using hx0.add hy0'
  have hnonneg :
      ∀ n, 0 ≤ dist ((x.1 n : UniformSpace.Completion X)) (y.1 n) := by
    intro n
    exact dist_nonneg
  have hle :
      ∀ n,
        dist ((x.1 n : UniformSpace.Completion X)) (y.1 n) ≤
          dist ((x.1 n : UniformSpace.Completion X))
              (helperForProposition_1_24_formalLimit_to_uniformCompletion (X := X) x) +
            dist ((y.1 n : UniformSpace.Completion X))
              (helperForProposition_1_24_formalLimit_to_uniformCompletion (X := X) x) := by
    intro n
    have hle' :
        dist ((x.1 n : UniformSpace.Completion X)) (y.1 n) ≤
          dist ((x.1 n : UniformSpace.Completion X))
              (helperForProposition_1_24_formalLimit_to_uniformCompletion (X := X) x) +
            dist (helperForProposition_1_24_formalLimit_to_uniformCompletion (X := X) x)
              (y.1 n : UniformSpace.Completion X) := by
      exact dist_triangle (x.1 n : UniformSpace.Completion X)
        (helperForProposition_1_24_formalLimit_to_uniformCompletion (X := X) x)
        (y.1 n : UniformSpace.Completion X)
    simpa [dist_comm] using hle'
  have hdist :
      Tendsto
        (fun n => dist ((x.1 n : UniformSpace.Completion X)) (y.1 n)) atTop (nhds 0) :=
    squeeze_zero hnonneg hle hsum
  have hdist' :
      Tendsto (fun n => dist (x.1 n) (y.1 n)) atTop (nhds 0) := by
    simpa [UniformSpace.Completion.dist_eq] using hdist
  have hrel : FormalLimitRel (X := X) x y := hdist'
  exact Quotient.sound hrel
#print axioms recovered_48
alias «helperForProposition_1_24_completion_to_uniformCompletion_injective» := recovered_48

theorem recovered_49 (X : Type u) [MetricSpace X] :
    Nonempty (CompletionViaFormalLimits X ≃ UniformSpace.Completion X) := by
  first
  | exact _root_.completionViaFormalLimits_equiv_uniformCompletion
  | exact _root_.completionViaFormalLimits_equiv_uniformCompletion (X := X)
  | solve | apply _root_.completionViaFormalLimits_equiv_uniformCompletion <;> assumption
  | solve | symm; apply _root_.completionViaFormalLimits_equiv_uniformCompletion <;> assumption

#print axioms recovered_49
alias «completionViaFormalLimits_equiv_uniformCompletion» := recovered_49

lemma recovered_50 (X : Type u) [MetricSpace X] :
    ∀ q : CompletionViaFormalLimits X, completionViaFormalLimitsDist X q q = 0 := by
  first
  | exact _root_.CompletionViaFormalLimits.dist_self
  | exact _root_.CompletionViaFormalLimits.dist_self (X := X)
  | solve | apply _root_.CompletionViaFormalLimits.dist_self <;> assumption
  | solve | symm; apply _root_.CompletionViaFormalLimits.dist_self <;> assumption

#print axioms recovered_50
alias «helperForProposition_1_24_completionDist_self» := recovered_50

lemma recovered_51 (X : Type u) [MetricSpace X] :
    ∀ qx qy : CompletionViaFormalLimits X,
      completionViaFormalLimitsDist X qx qy = completionViaFormalLimitsDist X qy qx := by
  first
  | exact _root_.CompletionViaFormalLimits.dist_comm
  | exact _root_.CompletionViaFormalLimits.dist_comm (X := X)
  | solve | apply _root_.CompletionViaFormalLimits.dist_comm <;> assumption
  | solve | symm; apply _root_.CompletionViaFormalLimits.dist_comm <;> assumption

#print axioms recovered_51
alias «helperForProposition_1_24_completionDist_comm» := recovered_51

lemma recovered_52 (X : Type u) [MetricSpace X] :
    ∀ qx qy qz : CompletionViaFormalLimits X,
      completionViaFormalLimitsDist X qx qz ≤
        completionViaFormalLimitsDist X qx qy + completionViaFormalLimitsDist X qy qz := by
  first
  | exact _root_.CompletionViaFormalLimits.dist_triangle
  | exact _root_.CompletionViaFormalLimits.dist_triangle (X := X)
  | solve | apply _root_.CompletionViaFormalLimits.dist_triangle <;> assumption
  | solve | symm; apply _root_.CompletionViaFormalLimits.dist_triangle <;> assumption

#print axioms recovered_52
alias «helperForProposition_1_24_completionDist_triangle» := recovered_52

lemma recovered_53 (X : Type u) [MetricSpace X] :
    ∀ {qx qy : CompletionViaFormalLimits X},
      completionViaFormalLimitsDist X qx qy = 0 → qx = qy := by
  first
  | exact _root_.CompletionViaFormalLimits.eq_of_dist_eq_zero
  | exact _root_.CompletionViaFormalLimits.eq_of_dist_eq_zero (X := X)
  | solve | apply _root_.CompletionViaFormalLimits.eq_of_dist_eq_zero <;> assumption
  | solve | symm; apply _root_.CompletionViaFormalLimits.eq_of_dist_eq_zero <;> assumption

#print axioms recovered_53
alias «helperForProposition_1_24_completionDist_eq_zero» := recovered_53

lemma recovered_54 (X : Type u) [MetricSpace X] :
    ∀ x y : CompletionViaFormalLimits X,
      (fun a b => ENNReal.ofReal (completionViaFormalLimitsDist X a b)) x y =
        ENNReal.ofReal (completionViaFormalLimitsDist X x y) := by
  intro x y
  rfl
#print axioms recovered_54
alias «helperForProposition_1_24_completion_edist_dist» := recovered_54

noncomputable def recovered_55 (X : Type u)
    [MetricSpace X] : PseudoMetricSpace (CompletionViaFormalLimits X) :=
  { dist := completionViaFormalLimitsDist X
    dist_self := helperForProposition_1_24_completionDist_self (X := X)
    dist_comm := helperForProposition_1_24_completionDist_comm (X := X)
    dist_triangle := helperForProposition_1_24_completionDist_triangle (X := X)
    edist := fun x y => ENNReal.ofReal (completionViaFormalLimitsDist X x y)
    edist_dist := helperForProposition_1_24_completion_edist_dist (X := X)
    toUniformSpace :=
      UniformSpace.ofDist (completionViaFormalLimitsDist X)
        (helperForProposition_1_24_completionDist_self (X := X))
        (helperForProposition_1_24_completionDist_comm (X := X))
        (helperForProposition_1_24_completionDist_triangle (X := X))
    toBornology :=
      Bornology.ofDist (completionViaFormalLimitsDist X)
        (helperForProposition_1_24_completionDist_comm (X := X))
        (helperForProposition_1_24_completionDist_triangle (X := X)) }

                                                                                                 

example : @recovered_55 = (by first | exact @_root_.CompletionViaFormalLimits.pseudoMetricSpace | (apply _root_.CompletionViaFormalLimits.pseudoMetricSpace <;> assumption) | (intros; apply _root_.CompletionViaFormalLimits.pseudoMetricSpace <;> assumption)) := rfl
#print axioms recovered_55
noncomputable abbrev helperForProposition_1_24_completionPseudoMetricSpace (X : Type u)
    [MetricSpace X] : PseudoMetricSpace (CompletionViaFormalLimits X) :=
  { dist := completionViaFormalLimitsDist X
    dist_self := helperForProposition_1_24_completionDist_self (X := X)
    dist_comm := helperForProposition_1_24_completionDist_comm (X := X)
    dist_triangle := helperForProposition_1_24_completionDist_triangle (X := X)
    edist := fun x y => ENNReal.ofReal (completionViaFormalLimitsDist X x y)
    edist_dist := helperForProposition_1_24_completion_edist_dist (X := X)
    toUniformSpace :=
      UniformSpace.ofDist (completionViaFormalLimitsDist X)
        (helperForProposition_1_24_completionDist_self (X := X))
        (helperForProposition_1_24_completionDist_comm (X := X))
        (helperForProposition_1_24_completionDist_triangle (X := X))
    toBornology :=
      Bornology.ofDist (completionViaFormalLimitsDist X)
        (helperForProposition_1_24_completionDist_comm (X := X))
        (helperForProposition_1_24_completionDist_triangle (X := X)) }

                                                                                                 

noncomputable def recovered_56 (X : Type u) [MetricSpace X] :
    MetricSpace (CompletionViaFormalLimits X) :=
  MetricSpace.mk
    (toPseudoMetricSpace := helperForProposition_1_24_completionPseudoMetricSpace (X := X))
    (helperForProposition_1_24_completionDist_eq_zero (X := X))

                                                                                                  
                                                                                            
                                                                        
                                                                                    
                                    

example : @recovered_56 = (by first | exact @_root_.CompletionViaFormalLimits.metricSpace | (apply _root_.CompletionViaFormalLimits.metricSpace <;> assumption) | (intros; apply _root_.CompletionViaFormalLimits.metricSpace <;> assumption)) := rfl
#print axioms recovered_56
noncomputable abbrev helperForProposition_1_24_completionMetricSpace (X : Type u) [MetricSpace X] :
    MetricSpace (CompletionViaFormalLimits X) :=
  MetricSpace.mk
    (toPseudoMetricSpace := helperForProposition_1_24_completionPseudoMetricSpace (X := X))
    (helperForProposition_1_24_completionDist_eq_zero (X := X))

                                                                                                  
                                                                                            
                                                                        
                                                                                    
                                    

theorem recovered_57 (X : Type u) [MetricSpace X] :
    (∀ x y x' y' : FormalLimit X,
      FormalLimitRel (X := X) x x' → FormalLimitRel (X := X) y y' →
        completionViaFormalLimitsDist X
            (Quotient.mk (FormalLimitSetoid (X := X)) x)
            (Quotient.mk (FormalLimitSetoid (X := X)) y) =
          completionViaFormalLimitsDist X
            (Quotient.mk (FormalLimitSetoid (X := X)) x')
            (Quotient.mk (FormalLimitSetoid (X := X)) y')) ∧
    Nonempty (MetricSpace (CompletionViaFormalLimits X)) := by
  first
  | exact _root_.completionViaFormalLimitsDist_wellDefined_and_metricSpace
  | exact _root_.completionViaFormalLimitsDist_wellDefined_and_metricSpace (X := X)
  | solve | apply _root_.completionViaFormalLimitsDist_wellDefined_and_metricSpace <;> assumption
  | solve | symm; apply _root_.completionViaFormalLimitsDist_wellDefined_and_metricSpace <;> assumption

#print axioms recovered_57
alias «completionViaFormalLimitsDist_wellDefined_and_metricSpace» := recovered_57

lemma recovered_58 (X : Type u) [MetricSpace X] :
    ∀ x y x' y' : FormalLimit X,
      FormalLimitRel (X := X) x x' → FormalLimitRel (X := X) y y' →
        completionViaFormalLimitsDist X
            (Quotient.mk (FormalLimitSetoid (X := X)) x)
            (Quotient.mk (FormalLimitSetoid (X := X)) y) =
          completionViaFormalLimitsDist X
            (Quotient.mk (FormalLimitSetoid (X := X)) x')
            (Quotient.mk (FormalLimitSetoid (X := X)) y') := by
  first
  | exact _root_.completionViaFormalLimitsDist_wellDefined
  | exact _root_.completionViaFormalLimitsDist_wellDefined (X := X)
  | solve | apply _root_.completionViaFormalLimitsDist_wellDefined <;> assumption
  | solve | symm; apply _root_.completionViaFormalLimitsDist_wellDefined <;> assumption

#print axioms recovered_58
alias «completionViaFormalLimitsDist_wellDefined» := recovered_58

noncomputable instance recovered_59 (X : Type u) [MetricSpace X] :
    MetricSpace (CompletionViaFormalLimits X) :=
  helperForProposition_1_24_completionMetricSpace (X := X)

                                                                                     

example : @recovered_59 = (by first | exact @_root_.completionViaFormalLimitsMetricSpace | (apply _root_.completionViaFormalLimitsMetricSpace <;> assumption) | (intros; apply _root_.completionViaFormalLimitsMetricSpace <;> assumption)) := rfl
#print axioms recovered_59
noncomputable abbrev completionViaFormalLimitsMetricSpace := @_root_.completionViaFormalLimitsMetricSpace

lemma recovered_60 (X : Type u) [MetricSpace X]
    (u : ℕ → CompletionViaFormalLimits X) :
    ∃ x : ℕ → FormalLimit X,
      ∀ n, u n = Quotient.mk (FormalLimitSetoid (X := X)) (x n) := by
  first
  | exact _root_.helperForTheorem_1_4_chooseRepresentatives
  | exact _root_.helperForTheorem_1_4_chooseRepresentatives (X := X) (u := u)
  | solve | apply _root_.helperForTheorem_1_4_chooseRepresentatives <;> assumption
  | solve | symm; apply _root_.helperForTheorem_1_4_chooseRepresentatives <;> assumption

#print axioms recovered_60
alias «helperForTheorem_1_4_chooseRepresentatives» := recovered_60

lemma recovered_61 (X : Type u) [MetricSpace X]
    (z : FormalLimit X) {m : ℕ → ℕ} (hm : StrictMono m) :
    CauchySeq (fun n => z.1 (m n)) := by
  exact z.2.comp_tendsto hm.tendsto_atTop
#print axioms recovered_61
alias «helperForTheorem_1_4_reindex_cauchy» := recovered_61

lemma recovered_62 (X : Type u) [MetricSpace X]
    (z : FormalLimit X) {m : ℕ → ℕ} (hm : StrictMono m) :
    FormalLimitRel (X := X) z
      ⟨fun n => z.1 (m n), helperForTheorem_1_4_reindex_cauchy (X := X) z hm⟩ := by
  have hz : CauchySeq z.1 := z.2
  have hz' := Metric.cauchySeq_iff.1 hz
  refine (Metric.tendsto_atTop.2 ?_)
  intro ε hε
  rcases hz' ε hε with ⟨N, hN⟩
  have htendsto : Tendsto m atTop atTop := hm.tendsto_atTop
  rcases (tendsto_atTop_atTop.1 htendsto N) with ⟨K, hK⟩
  refine ⟨max N K, ?_⟩
  intro n hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnK : K ≤ n := le_trans (le_max_right _ _) hn
  have hmN : N ≤ m n := hK n hnK
  have hdist : dist (z.1 n) (z.1 (m n)) < ε := hN n hnN (m n) hmN
  simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hdist
#print axioms recovered_62
alias «helperForTheorem_1_4_equiv_reindex» := recovered_62

lemma recovered_63 (X : Type u) [MetricSpace X]
    {x y : FormalLimit X} {r : ℝ}
    (h : helperForProposition_1_24_formalLimitDist (X := X) x y < r) :
    ∃ N, ∀ n ≥ N, dist (x.1 n) (y.1 n) < r := by
  first
  | exact _root_.FormalLimit.eventually_dist_lt
  | exact _root_.FormalLimit.eventually_dist_lt (X := X) (x := x) (y := y) (r := r) (h := h)
  | solve | apply _root_.FormalLimit.eventually_dist_lt <;> assumption
  | solve | symm; apply _root_.FormalLimit.eventually_dist_lt <;> assumption

#print axioms recovered_63
alias «helperForTheorem_1_4_eventually_dist_lt» := recovered_63

lemma recovered_64 (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, (1 / 2 : ℝ) ^ (n + 2) < ε := by
  first
  | exact _root_.helperForTheorem_1_4_pow_eventually_lt
  | exact _root_.helperForTheorem_1_4_pow_eventually_lt (ε := ε) (hε := hε)
  | solve | apply _root_.helperForTheorem_1_4_pow_eventually_lt <;> assumption
  | solve | symm; apply _root_.helperForTheorem_1_4_pow_eventually_lt <;> assumption

#print axioms recovered_64
alias «helperForTheorem_1_4_pow_eventually_lt» := recovered_64

lemma recovered_65 (X : Type u) [MetricSpace X]
    (u : ℕ → CompletionViaFormalLimits X) (hu : CauchySeq u) :
    ∃ m : ℕ → ℕ, StrictMono m ∧
      ∀ n, dist (u (m n)) (u (m (n + 1))) < (1 / 2 : ℝ) ^ (n + 2) := by
  classical
  have hCauchy := (Metric.cauchySeq_iff).1 hu
  let r : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (n + 2)
  have hrpos : ∀ n, 0 < r n := by
    intro n
    have hhalf : (0 : ℝ) < (1 / 2 : ℝ) := by
      norm_num
    exact pow_pos hhalf (n + 2)
  let N : ℕ → ℕ := fun n => Classical.choose (hCauchy (r n) (hrpos n))
  have hN :
      ∀ n, ∀ j ≥ N n, ∀ k ≥ N n, dist (u j) (u k) < r n := by
    intro n
    exact Classical.choose_spec (hCauchy (r n) (hrpos n))
  let m : ℕ → ℕ :=
    Nat.rec (N 0) (fun n mn => max (mn + 1) (N (n + 1)))
  have hm_step : ∀ n, m n + 1 ≤ m (n + 1) := by
    intro n
    have hle : m n + 1 ≤ max (m n + 1) (N (n + 1)) := le_max_left _ _
    simpa [m] using hle
  have hm_lt : ∀ n, m n < m (n + 1) := by
    intro n
    exact lt_of_lt_of_le (Nat.lt_succ_self (m n)) (hm_step n)
  have hm_strict : StrictMono m := strictMono_nat_of_lt_succ hm_lt
  have hm_ge : ∀ n, N n ≤ m n := by
    intro n
    cases n with
    | zero =>
        simp [m]
    | succ n =>
        have hle : N (n + 1) ≤ max (m n + 1) (N (n + 1)) := le_max_right _ _
        simpa [m] using hle
  refine ⟨m, hm_strict, ?_⟩
  intro n
  have hmN : N n ≤ m n := hm_ge n
  have hmN' : N n ≤ m (n + 1) := by
    have hle : m n + 1 ≤ m (n + 1) := hm_step n
    have hle' : N n ≤ m n + 1 := Nat.le_succ_of_le hmN
    exact le_trans hle' hle
  exact hN n (m n) hmN (m (n + 1)) hmN'
#print axioms recovered_65
alias «helperForTheorem_1_4_cauchySeq_subseq_geometric» := recovered_65

lemma recovered_66 (X : Type u) [MetricSpace X]
    {u : ℕ → CompletionViaFormalLimits X} {m : ℕ → ℕ}
    {x : ℕ → FormalLimit X}
    (hx : ∀ n, u (m n) = Quotient.mk (FormalLimitSetoid (X := X)) (x n))
    (hsmall : ∀ n, dist (u (m n)) (u (m (n + 1))) < (1 / 2 : ℝ) ^ (n + 2)) :
    ∃ k : ℕ → ℕ, Monotone k ∧
      (∀ n, ∀ j ≥ k n, dist ((x n).1 j) ((x (n + 1)).1 j) < (1 / 2 : ℝ) ^ (n + 2)) ∧
      (∀ n, ∀ j ≥ k n,
        dist ((x (n + 1)).1 (k n)) ((x (n + 1)).1 j) < (1 / 2 : ℝ) ^ (n + 2)) := by
  classical
  let r : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (n + 2)
  have hdist_rep :
      ∀ n, helperForProposition_1_24_formalLimitDist (X := X) (x n) (x (n + 1)) < r n := by
    intro n
    have hsmall' :
        completionViaFormalLimitsDist X (u (m n)) (u (m (n + 1))) < r n := by
      simpa [r] using hsmall n
    simpa [completionViaFormalLimitsDist, hx n, hx (n + 1)] using hsmall'
  let N1 : ℕ → ℕ := fun n =>
    Classical.choose
      (helperForTheorem_1_4_eventually_dist_lt (X := X)
        (x := x n) (y := x (n + 1)) (r := r n) (hdist_rep n))
  have hN1 :
      ∀ n, ∀ j ≥ N1 n, dist ((x n).1 j) ((x (n + 1)).1 j) < r n := by
    intro n
    exact Classical.choose_spec
      (helperForTheorem_1_4_eventually_dist_lt (X := X)
        (x := x n) (y := x (n + 1)) (r := r n) (hdist_rep n))
  have hrpos : ∀ n, 0 < r n := by
    intro n
    have hhalf : (0 : ℝ) < (1 / 2 : ℝ) := by
      norm_num
    exact pow_pos hhalf (n + 2)
  have hCauchy : ∀ n, CauchySeq (x (n + 1)).1 := by
    intro n
    exact (x (n + 1)).2
  have hCauchy' :
      ∀ n, ∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ k ≥ N,
        dist ((x (n + 1)).1 j) ((x (n + 1)).1 k) < ε := by
    intro n
    exact (Metric.cauchySeq_iff).1 (hCauchy n)
  let N2 : ℕ → ℕ := fun n => Classical.choose (hCauchy' n (r n) (hrpos n))
  have hN2 :
      ∀ n, ∀ j ≥ N2 n, ∀ k ≥ N2 n,
        dist ((x (n + 1)).1 j) ((x (n + 1)).1 k) < r n := by
    intro n
    exact Classical.choose_spec (hCauchy' n (r n) (hrpos n))
  let k : ℕ → ℕ :=
    Nat.rec (max (N1 0) (N2 0))
      (fun n kn => max kn (max (N1 (n + 1)) (N2 (n + 1))))
  have hk_step : ∀ n, k n ≤ k (n + 1) := by
    intro n
    have hle : k n ≤ max (k n) (max (N1 (n + 1)) (N2 (n + 1))) := le_max_left _ _
    simpa [k] using hle
  have hkmono : Monotone k := monotone_nat_of_le_succ hk_step
  have hk_ge_N1 : ∀ n, N1 n ≤ k n := by
    intro n
    cases n with
    | zero =>
        simp [k]
    | succ n =>
        have hle : N1 (n + 1) ≤ max (k n) (max (N1 (n + 1)) (N2 (n + 1))) := by
          exact le_trans (le_max_left _ _) (le_max_right _ _)
        simpa [k] using hle
  have hk_ge_N2 : ∀ n, N2 n ≤ k n := by
    intro n
    cases n with
    | zero =>
        simp [k]
    | succ n =>
        have hle : N2 (n + 1) ≤ max (k n) (max (N1 (n + 1)) (N2 (n + 1))) := by
          exact le_trans (le_max_right _ _) (le_max_right _ _)
        simpa [k] using hle
  refine ⟨k, hkmono, ?_, ?_⟩
  · intro n j hj
    have hN1' : N1 n ≤ j := le_trans (hk_ge_N1 n) hj
    exact hN1 n j hN1'
  · intro n j hj
    have hN2' : N2 n ≤ k n := hk_ge_N2 n
    have hN2j : N2 n ≤ j := le_trans hN2' hj
    exact hN2 n (k n) hN2' j hN2j
#print axioms recovered_66
alias «helperForTheorem_1_4_diagonal_index» := recovered_66

lemma recovered_67 (X : Type u) [MetricSpace X]
    {x : ℕ → FormalLimit X} {k : ℕ → ℕ} (hkmono : Monotone k)
    (hA : ∀ n, ∀ j ≥ k n,
      dist ((x n).1 j) ((x (n + 1)).1 j) < (1 / 2 : ℝ) ^ (n + 2))
    (hB : ∀ n, ∀ j ≥ k n,
      dist ((x (n + 1)).1 (k n)) ((x (n + 1)).1 j) < (1 / 2 : ℝ) ^ (n + 2)) :
    CauchySeq (fun n => (x n).1 (k n)) := by
  first
  | exact _root_.helperForTheorem_1_4_diagonal_cauchy
  | exact _root_.helperForTheorem_1_4_diagonal_cauchy (X := X) (x := x) (k := k) (hkmono := hkmono) (hA := hA) (hB := hB)
  | solve | apply _root_.helperForTheorem_1_4_diagonal_cauchy <;> assumption
  | solve | symm; apply _root_.helperForTheorem_1_4_diagonal_cauchy <;> assumption

#print axioms recovered_67
alias «helperForTheorem_1_4_diagonal_cauchy» := recovered_67

lemma recovered_68 {X : Type u} [MetricSpace X]
    {u : ℕ → X} (hu : CauchySeq u) {m : ℕ → ℕ} (hm : StrictMono m) {a : X}
    (hsub : Tendsto (fun n => u (m n)) atTop (nhds a)) :
    Tendsto u atTop (nhds a) := by
  first
  | exact _root_.helperForTheorem_1_4_tendsto_of_cauchy_of_subseq
  | exact _root_.helperForTheorem_1_4_tendsto_of_cauchy_of_subseq (X := X) (u := u) (hu := hu) (m := m) (hm := hm) (a := a) (hsub := hsub)
  | solve | apply _root_.helperForTheorem_1_4_tendsto_of_cauchy_of_subseq <;> assumption
  | solve | symm; apply _root_.helperForTheorem_1_4_tendsto_of_cauchy_of_subseq <;> assumption

#print axioms recovered_68
alias «helperForTheorem_1_4_tendsto_of_cauchy_of_subseq» := recovered_68
end Section04
end Chap01



end Recovery_F_2c11bcdec8d7287f8204689e

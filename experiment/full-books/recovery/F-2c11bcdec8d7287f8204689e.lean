import Lean
import Mathlib
import Analysis2_Tao_2022.Chap01.section04_part1
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2c11bcdec8d7287f8204689e



section Chap01
section Section04

open Filter

/-  Definition 1.16 (Subsequences): Let `(X,d)` be a metric space, let `(x^(n))_{n=m}^infty` be a
sequence in `X`, and let `(n_j)` be a strictly increasing sequence of integers with `n_j >= m`
(equivalently, `m <= n_1 < n_2 < n_3 < ...`). The sequence `(x^(n_j))_{j=1}^infty` is called a
subsequence of `(x^(n))_{n=m}^infty`. -/

def recovered_0 {X : Type*} [MetricSpace X] (x : Nat -> X) (m : Nat) (y : Nat -> X) : Prop :=
  Exists fun n : Nat -> Nat =>
    And (StrictMono n) (And (forall j, m <= n j) (y = fun j => x (n j)))

/-  Lemma 1.2: Let `(X,d)` be a metric space, `(x^{(n)})` a sequence in `X`, and `x0 ∈ X`. If
`x^{(n)} → x0` as `n → ∞`, then for every strictly increasing sequence of indices `(n_j)`, the
subsequence `(x^{(n_j)})` converges to `x0`. -/
/- A strictly increasing subsequence of a convergent sequence has the same limit. -/

example : @recovered_0 = @_root_.IsSubsequenceFrom := rfl
#print axioms recovered_0

lemma recovered_1 {X : Type*} [MetricSpace X] (x : ℕ → X) {x0 : X}
    (hx : Tendsto x atTop (nhds x0)) {n : ℕ → ℕ} (hn : StrictMono n) :
    Tendsto (fun j => x (n j)) atTop (nhds x0) := by
  first
  | exact _root_.tendsto_subseq_of_tendsto
  | solve | apply _root_.tendsto_subseq_of_tendsto <;> assumption

#print axioms recovered_1

def recovered_2 {X : Type*} [MetricSpace X] (x : Nat → X) (m : Nat) (L : X) : Prop :=
  ∀ N ≥ m, ∀ ε > 0, ∃ n ≥ N, dist (x n) L ≤ ε

/-  A point is a limit point of a sequence from index `m` if every tail gets within any `ε > 0`. -/

example : @recovered_2 = @_root_.IsLimitPointSeqFrom := rfl
#print axioms recovered_2

lemma recovered_3 {X : Type*} [MetricSpace X] (x : Nat → X) (m : Nat) (L : X) :
    IsLimitPointSeqFrom x m L ↔ ∀ N ≥ m, ∀ ε > 0, ∃ n ≥ N, dist (x n) L ≤ ε := by
  first
  | exact _root_.isLimitPointSeqFrom_iff
  | solve | apply _root_.isLimitPointSeqFrom_iff <;> assumption

#print axioms recovered_3

def recovered_4 {X : Type*} [MetricSpace X] (x : Nat → X) (m : Nat) : Prop :=
  ∀ ε > 0, ∃ N ≥ m, ∀ j ≥ N, ∀ k ≥ N, dist (x j) (x k) < ε

/-  A Cauchy sequence from index `m` gives a `CauchySeq` for the shifted tail. -/

example : @recovered_4 = @_root_.IsCauchySeqFrom := rfl
#print axioms recovered_4

lemma recovered_5 {X : Type*} [MetricSpace X] (x : ℕ → X) (m : ℕ) :
    IsCauchySeqFrom x m → CauchySeq (fun n => x (n + m)) := by
  first
  | exact _root_.isCauchySeqFrom_imp_cauchySeq_tail
  | solve | apply _root_.isCauchySeqFrom_imp_cauchySeq_tail <;> assumption

#print axioms recovered_5

lemma recovered_6 {X : Type*} [MetricSpace X] (x : ℕ → X) (m : ℕ) :
    CauchySeq (fun n => x (n + m)) → IsCauchySeqFrom x m := by
  first
  | exact _root_.cauchySeq_tail_imp_isCauchySeqFrom
  | solve | apply _root_.cauchySeq_tail_imp_isCauchySeqFrom <;> assumption

#print axioms recovered_6

lemma recovered_7 {X : Type*} [MetricSpace X] (x : Nat → X) (m : Nat) :
    IsCauchySeqFrom x m ↔ CauchySeq (fun n => x (n + m)) := by
  first
  | exact _root_.isCauchySeqFrom_iff_cauchySeq_tail
  | solve | apply _root_.isCauchySeqFrom_iff_cauchySeq_tail <;> assumption

#print axioms recovered_7

lemma recovered_8 (k : ℕ) : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by
  first
  | exact _root_.helperForProposition_1_19_one_div_pos
  | solve | apply _root_.helperForProposition_1_19_one_div_pos <;> assumption

#print axioms recovered_8

lemma recovered_9 {X : Type*} [MetricSpace X] (x : ℕ → X) (m : ℕ)
    (L : X) (h : ∀ ε > 0, ∀ N ≥ m, ∃ n ≥ N, dist (x n) L < ε) :
    ∀ ε > 0, ∀ N, ∃ n ≥ N, dist (x n) L < ε := by
  first
  | exact _root_.helperForProposition_1_19_extend_tail
  | solve | apply _root_.helperForProposition_1_19_extend_tail <;> assumption

#print axioms recovered_9

lemma recovered_10 (f : ℕ → ℝ) (hf0 : ∀ k, 0 ≤ f k)
    (hf : ∀ k, f k ≤ (1 : ℝ) / ((k : ℝ) + 1)) : Tendsto f atTop (nhds 0) := by
  first
  | exact _root_.helperForProposition_1_19_tendsto_of_one_div_bound
  | solve | apply _root_.helperForProposition_1_19_tendsto_of_one_div_bound <;> assumption

#print axioms recovered_10

lemma recovered_11 {X : Type*} [MetricSpace X] (x : ℕ → X) (m : ℕ)
    (L : X) :
    (∀ ε > 0, ∀ N ≥ m, ∃ n ≥ N, dist (x n) L < ε) ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ m ≤ n 0 ∧
        Tendsto (fun j => dist (x (n j)) L) atTop (nhds 0) := by
  first
  | exact _root_.limitPointSeqFrom_iff_subseq_tendsto
  | solve | apply _root_.limitPointSeqFrom_iff_subseq_tendsto <;> assumption

#print axioms recovered_11

lemma recovered_12 {X : Type*} [MetricSpace X] (x : ℕ → X)
    (m : ℕ) (x0 : X) {N0 j : ℕ} {r : ℝ}
    (h : ∀ n ≥ N0, dist (x (n + m)) x0 < r) (hj : N0 + m ≤ j) :
    dist (x j) x0 < r := by
  first
  | exact _root_.helperForLemma_1_3_dist_lt_of_tail_dist_lt
  | solve | apply _root_.helperForLemma_1_3_dist_lt_of_tail_dist_lt <;> assumption

#print axioms recovered_12

lemma recovered_13 {X : Type*} [MetricSpace X] (x : ℕ → X) (m : ℕ) {x0 : X}
    (hx : Tendsto (fun n => x (n + m)) atTop (nhds x0)) : IsCauchySeqFrom x m := by
  first
  | exact _root_.convergentSeqFrom_isCauchy
  | solve | apply _root_.convergentSeqFrom_isCauchy <;> assumption

#print axioms recovered_13

lemma recovered_14 {n : ℕ → ℕ} (hn : StrictMono n) (N : ℕ) :
    ∃ J, ∀ j ≥ J, N ≤ n j := by
  first
  | exact _root_.helperForLemma_1_4_eventually_ge_subseqIndex
  | solve | apply _root_.helperForLemma_1_4_eventually_ge_subseqIndex <;> assumption

#print axioms recovered_14

lemma recovered_15 {X : Type*} [MetricSpace X] (x : ℕ → X)
    {x0 : X} {n : ℕ → ℕ} (hn : StrictMono n)
    (hsub : Tendsto (fun j => x (n j)) atTop (nhds x0)) {N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ j, N ≤ n j ∧ dist (x (n j)) x0 < ε := by
  first
  | exact _root_.helperForLemma_1_4_choose_subseqIndex_close
  | solve | apply _root_.helperForLemma_1_4_choose_subseqIndex_close <;> assumption

#print axioms recovered_15

lemma recovered_16 {X : Type*} [MetricSpace X] (x : ℕ → X)
    (m : ℕ) {x0 : X} (hx : IsCauchySeqFrom x m) {n : ℕ → ℕ} (hn : StrictMono n)
    (hnm : ∀ j, m ≤ n j) (hsub : Tendsto (fun j => x (n j)) atTop (nhds x0)) :
    Tendsto (fun k => x (k + m)) atTop (nhds x0) := by
  first
  | exact _root_.tendsto_of_cauchySeqFrom_of_subseq_tendsto
  | solve | apply _root_.tendsto_of_cauchySeqFrom_of_subseq_tendsto <;> assumption

#print axioms recovered_16

lemma recovered_17 {n : ℕ → ℕ} (hn : StrictMono n) {N j : ℕ}
    (hNj : N ≤ j) : N ≤ n j := by
  first
  | exact _root_.helperForLemma_1_5_le_apply_of_le
  | solve | apply _root_.helperForLemma_1_5_le_apply_of_le <;> assumption

#print axioms recovered_17

lemma recovered_18 {X : Type*} [MetricSpace X] (x : ℕ → X) (m : ℕ) (y : ℕ → X)
    (hx : IsCauchySeqFrom x m) (hsub : IsSubsequenceFrom x m y) :
    IsCauchySeqFrom y 0 := by
  first
  | exact _root_.cauchySeqFrom_subseq
  | solve | apply _root_.cauchySeqFrom_subseq <;> assumption

#print axioms recovered_18

def recovered_19 (X : Type*) [MetricSpace X] : Prop :=
  ∀ x : ℕ → X, CauchySeq x → ∃ L : X, Tendsto x atTop (nhds L)

/-  The book's Cauchy-sequence definition of completeness is equivalent to `CompleteSpace`. -/

example : @recovered_19 = @_root_.IsCompleteMetricSpace := rfl
#print axioms recovered_19

theorem recovered_20 (X : Type*) [MetricSpace X] :
    IsCompleteMetricSpace X ↔ CompleteSpace X := by
  first
  | exact _root_.isCompleteMetricSpace_iff_completeSpace
  | solve | apply _root_.isCompleteMetricSpace_iff_completeSpace <;> assumption

#print axioms recovered_20

theorem recovered_21 {X : Type*} [MetricSpace X] {Y : Set X} :
    (CompleteSpace Y → IsClosed Y) ∧ (CompleteSpace X → IsClosed Y → CompleteSpace Y) := by
  first
  | exact _root_.completeSpace_subtype_closed
  | solve | apply _root_.completeSpace_subtype_closed <;> assumption

#print axioms recovered_21

lemma recovered_22 {X : Type*} [MetricSpace X] (x : ℕ → X)
    (m : ℕ) (L : X) (hL : ∀ ε > 0, ∀ N ≥ m, ∃ n ≥ N, dist (x n) L < ε) :
    ∀ ε > 0, ∃ n ≥ m, dist (x n) L < ε := by
  first
  | exact _root_.helperForProposition_1_21_exists_index_ge_m
  | solve | apply _root_.helperForProposition_1_21_exists_index_ge_m <;> assumption

#print axioms recovered_22

lemma recovered_23 {X : Type*} (x : ℕ → X) (m n : ℕ) (hn : n ≥ m) :
    x n ∈ {a | ∃ n ≥ m, a = x n} := by
  first
  | exact _root_.helperForProposition_1_21_mem_tail_set
  | solve | apply _root_.helperForProposition_1_21_mem_tail_set <;> assumption

#print axioms recovered_23

lemma recovered_24 {X : Type*} [MetricSpace X] (x : ℕ → X) (m : ℕ) (L : X)
    (hL : ∀ ε > 0, ∀ N ≥ m, ∃ n ≥ N, dist (x n) L < ε) :
    ∀ ε > 0, ∃ a ∈ {a | ∃ n ≥ m, a = x n}, dist a L < ε := by
  first
  | exact _root_.limitPointSeqFrom_adherent_point
  | solve | apply _root_.limitPointSeqFrom_adherent_point <;> assumption

#print axioms recovered_24

theorem recovered_25 {X : Type*} [MetricSpace X] (x : ℕ → X) {x0 y0 : X}
    (hx : CauchySeq x) (hx' : Tendsto x atTop (nhds x0))
    (hy' : Tendsto x atTop (nhds y0)) :
    x0 = y0 := by
  first
  | exact _root_.cauchySeq_limit_unique
  | solve | apply _root_.cauchySeq_limit_unique <;> assumption

#print axioms recovered_25

lemma recovered_26 {X : Type*} [MetricSpace X] (x : ℕ → X) {x0 y0 : X}
    (hx : CauchySeq x) (hx' : Tendsto x atTop (nhds x0))
    (hy' : Tendsto x atTop (nhds y0)) :
    x0 = y0 := by
  first
  | exact _root_.cauchySeq_limit_unique'
  | solve | apply _root_.cauchySeq_limit_unique' <;> assumption

#print axioms recovered_26

def recovered_27 (X : Type u) [MetricSpace X] : Type u :=
  { x : ℕ → X // CauchySeq x }

/-  The relation identifying two formal limits when their pointwise distance tends to `0`. -/

example : @recovered_27 = @_root_.FormalLimit := rfl
#print axioms recovered_27

def recovered_28 (X : Type u) [MetricSpace X] (x y : FormalLimit X) : Prop :=
  Tendsto (fun n => dist (x.1 n) (y.1 n)) atTop (nhds 0)

/-  Helper for Proposition 1.23: reflexivity of the formal-limit relation. -/

example : @recovered_28 = @_root_.FormalLimitRel := rfl
#print axioms recovered_28

lemma recovered_29 (X : Type u) [MetricSpace X] (x : FormalLimit X) :
    FormalLimitRel (X := X) x x := by
  first
  | exact _root_.helperForProposition_1_23_refl
  | solve | apply _root_.helperForProposition_1_23_refl <;> assumption

#print axioms recovered_29

lemma recovered_30 (X : Type u) [MetricSpace X] (x y : FormalLimit X) :
    FormalLimitRel (X := X) x y → FormalLimitRel (X := X) y x := by
  first
  | exact _root_.helperForProposition_1_23_symm
  | solve | apply _root_.helperForProposition_1_23_symm <;> assumption

#print axioms recovered_30

lemma recovered_31 (X : Type u) [MetricSpace X]
    (x y z : FormalLimit X) :
    FormalLimitRel (X := X) x y → FormalLimitRel (X := X) y z →
      FormalLimitRel (X := X) x z := by
  first
  | exact _root_.helperForProposition_1_23_trans
  | solve | apply _root_.helperForProposition_1_23_trans <;> assumption

#print axioms recovered_31

lemma recovered_32 (X : Type u) [MetricSpace X] :
    Equivalence (FormalLimitRel (X := X)) := by
  first
  | exact _root_.formalLimitRel_equivalence
  | solve | apply _root_.formalLimitRel_equivalence <;> assumption

#print axioms recovered_32

def recovered_33 (X : Type u) [MetricSpace X] : Setoid (FormalLimit X) :=
  { r := FormalLimitRel (X := X), iseqv := formalLimitRel_equivalence (X := X) }

/-  Helper for Proposition 1.24: the completion via formal limits as a quotient of formal symbols. -/

example : @recovered_33 = @_root_.FormalLimitSetoid := rfl
#print axioms recovered_33

def recovered_34 (X : Type u) [MetricSpace X] : Type u :=
  Quotient (FormalLimitSetoid (X := X))

/-  Helper for Proposition 1.24: the pointwise distance between two Cauchy representatives is
itself a Cauchy sequence. -/

example : @recovered_34 = @_root_.CompletionViaFormalLimits := rfl
#print axioms recovered_34

lemma recovered_35 (X : Type u) [MetricSpace X] (x y : FormalLimit X) :
    CauchySeq (fun n : ℕ => dist (x.1 n) (y.1 n)) := by
  first
  | exact _root_.helperForProposition_1_24_distSeq_cauchy
  | solve | apply _root_.helperForProposition_1_24_distSeq_cauchy <;> assumption

#print axioms recovered_35

noncomputable def recovered_36 (X : Type u) [MetricSpace X]
    (x y : FormalLimit X) : ℝ :=
  limUnder atTop (fun n : ℕ => dist (x.1 n) (y.1 n))

/-  Helper for Proposition 1.24: the representative-level distance is the limit of pointwise
distances. -/

example : @recovered_36 = @_root_.helperForProposition_1_24_formalLimitDist := rfl
#print axioms recovered_36

lemma recovered_37 (X : Type u) [MetricSpace X]
    (x y : FormalLimit X) :
    Tendsto (fun n : ℕ => dist (x.1 n) (y.1 n)) atTop
      (nhds (helperForProposition_1_24_formalLimitDist (X := X) x y)) := by
  first
  | exact _root_.helperForProposition_1_24_formalLimitDist_tendsto
  | solve | apply _root_.helperForProposition_1_24_formalLimitDist_tendsto <;> assumption

#print axioms recovered_37

lemma recovered_38 (X : Type u) [MetricSpace X]
    (x y x' y' : FormalLimit X) :
    FormalLimitRel (X := X) x x' → FormalLimitRel (X := X) y y' →
      helperForProposition_1_24_formalLimitDist (X := X) x y =
        helperForProposition_1_24_formalLimitDist (X := X) x' y' := by
  first
  | exact _root_.helperForProposition_1_24_formalLimitDist_congr
  | solve | apply _root_.helperForProposition_1_24_formalLimitDist_congr <;> assumption

#print axioms recovered_38

noncomputable def recovered_39 (X : Type u) [MetricSpace X] :
    CompletionViaFormalLimits X → CompletionViaFormalLimits X → ℝ :=
  fun qx qy =>
    Quotient.liftOn₂ qx qy
      (fun x y => helperForProposition_1_24_formalLimitDist (X := X) x y)
      (helperForProposition_1_24_formalLimitDist_congr (X := X))

/-  Helper for Proposition 1.24: the coerced sequence of a formal limit is Cauchy in the completion. -/

example : @recovered_39 = @_root_.completionViaFormalLimitsDist := rfl
#print axioms recovered_39

lemma recovered_40 (X : Type u) [MetricSpace X]
    (x : FormalLimit X) :
    CauchySeq (fun n => (x.1 n : UniformSpace.Completion X)) := by
  first
  | exact _root_.helperForProposition_1_24_formalLimit_coe_cauchy
  | solve | apply _root_.helperForProposition_1_24_formalLimit_coe_cauchy <;> assumption

#print axioms recovered_40

noncomputable def recovered_41 (X : Type u)
    [MetricSpace X] (x : FormalLimit X) : UniformSpace.Completion X :=
  let hCauchy :
      CauchySeq (fun n => (x.1 n : UniformSpace.Completion X)) :=
    helperForProposition_1_24_formalLimit_coe_cauchy (X := X) x
  let _ : Nonempty (UniformSpace.Completion X) := hCauchy.1.nonempty
  limUnder atTop (fun n => (x.1 n : UniformSpace.Completion X))

/-  Helper for Proposition 1.24: the coerced sequence converges to its chosen completion point. -/

example : @recovered_41 = @_root_.helperForProposition_1_24_formalLimit_to_uniformCompletion := rfl
#print axioms recovered_41

lemma recovered_42 (X : Type u)
    [MetricSpace X] (x : FormalLimit X) :
    Tendsto (fun n => (x.1 n : UniformSpace.Completion X)) atTop
      (nhds (helperForProposition_1_24_formalLimit_to_uniformCompletion (X := X) x)) := by
  first
  | exact _root_.helperForProposition_1_24_formalLimit_to_uniformCompletion_tendsto
  | solve | apply _root_.helperForProposition_1_24_formalLimit_to_uniformCompletion_tendsto <;> assumption

#print axioms recovered_42

lemma recovered_43 (X : Type u)
    [MetricSpace X] (x y : FormalLimit X) :
    FormalLimitRel (X := X) x y →
      helperForProposition_1_24_formalLimit_to_uniformCompletion (X := X) x =
        helperForProposition_1_24_formalLimit_to_uniformCompletion (X := X) y := by
  first
  | exact _root_.helperForProposition_1_24_formalLimit_to_uniformCompletion_congr
  | solve | apply _root_.helperForProposition_1_24_formalLimit_to_uniformCompletion_congr <;> assumption

#print axioms recovered_43

noncomputable def recovered_44 (X : Type u)
    [MetricSpace X] :
    CompletionViaFormalLimits X → UniformSpace.Completion X :=
  Quotient.lift (helperForProposition_1_24_formalLimit_to_uniformCompletion (X := X))
    (helperForProposition_1_24_formalLimit_to_uniformCompletion_congr (X := X))

/-  Helper for Proposition 1.24: powers of `1/2` tend to `0`. -/

example : @recovered_44 = @_root_.helperForProposition_1_24_completion_to_uniformCompletion := rfl
#print axioms recovered_44

lemma recovered_45 :
    Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds (0 : ℝ)) := by
  first
  | exact _root_.helperForProposition_1_24_tendsto_pow_one_half
  | solve | apply _root_.helperForProposition_1_24_tendsto_pow_one_half <;> assumption

#print axioms recovered_45

lemma recovered_46 (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, (1 / 2 : ℝ) ^ n < ε := by
  first
  | exact _root_.helperForProposition_1_24_pow_eventually_lt
  | solve | apply _root_.helperForProposition_1_24_pow_eventually_lt <;> assumption

#print axioms recovered_46

lemma recovered_47 (X : Type u)
    [MetricSpace X] :
    Function.Surjective (helperForProposition_1_24_completion_to_uniformCompletion (X := X)) := by
  first
  | exact _root_.helperForProposition_1_24_completion_to_uniformCompletion_surjective
  | solve | apply _root_.helperForProposition_1_24_completion_to_uniformCompletion_surjective <;> assumption

#print axioms recovered_47

lemma recovered_48 (X : Type u)
    [MetricSpace X] :
    Function.Injective (helperForProposition_1_24_completion_to_uniformCompletion (X := X)) := by
  first
  | exact _root_.helperForProposition_1_24_completion_to_uniformCompletion_injective
  | solve | apply _root_.helperForProposition_1_24_completion_to_uniformCompletion_injective <;> assumption

#print axioms recovered_48

theorem recovered_49 (X : Type u) [MetricSpace X] :
    Nonempty (CompletionViaFormalLimits X ≃ UniformSpace.Completion X) := by
  first
  | exact _root_.completionViaFormalLimits_equiv_uniformCompletion
  | solve | apply _root_.completionViaFormalLimits_equiv_uniformCompletion <;> assumption

#print axioms recovered_49

lemma recovered_50 (X : Type u) [MetricSpace X] :
    ∀ q : CompletionViaFormalLimits X, completionViaFormalLimitsDist X q q = 0 := by
  first
  | exact _root_.helperForProposition_1_24_completionDist_self
  | solve | apply _root_.helperForProposition_1_24_completionDist_self <;> assumption

#print axioms recovered_50

lemma recovered_51 (X : Type u) [MetricSpace X] :
    ∀ qx qy : CompletionViaFormalLimits X,
      completionViaFormalLimitsDist X qx qy = completionViaFormalLimitsDist X qy qx := by
  first
  | exact _root_.helperForProposition_1_24_completionDist_comm
  | solve | apply _root_.helperForProposition_1_24_completionDist_comm <;> assumption

#print axioms recovered_51

lemma recovered_52 (X : Type u) [MetricSpace X] :
    ∀ qx qy qz : CompletionViaFormalLimits X,
      completionViaFormalLimitsDist X qx qz ≤
        completionViaFormalLimitsDist X qx qy + completionViaFormalLimitsDist X qy qz := by
  first
  | exact _root_.helperForProposition_1_24_completionDist_triangle
  | solve | apply _root_.helperForProposition_1_24_completionDist_triangle <;> assumption

#print axioms recovered_52

lemma recovered_53 (X : Type u) [MetricSpace X] :
    ∀ {qx qy : CompletionViaFormalLimits X},
      completionViaFormalLimitsDist X qx qy = 0 → qx = qy := by
  first
  | exact _root_.helperForProposition_1_24_completionDist_eq_zero
  | solve | apply _root_.helperForProposition_1_24_completionDist_eq_zero <;> assumption

#print axioms recovered_53

lemma recovered_54 (X : Type u) [MetricSpace X] :
    ∀ x y : CompletionViaFormalLimits X,
      (fun a b => ENNReal.ofReal (completionViaFormalLimitsDist X a b)) x y =
        ENNReal.ofReal (completionViaFormalLimitsDist X x y) := by
  first
  | exact _root_.helperForProposition_1_24_completion_edist_dist
  | solve | apply _root_.helperForProposition_1_24_completion_edist_dist <;> assumption

#print axioms recovered_54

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

/-  Helper for Proposition 1.24: the formal-limit completion carries a metric-space structure. -/

example : @recovered_55 = @_root_.helperForProposition_1_24_completionPseudoMetricSpace := rfl
#print axioms recovered_55

noncomputable def recovered_56 (X : Type u) [MetricSpace X] :
    MetricSpace (CompletionViaFormalLimits X) :=
  MetricSpace.mk
    (toPseudoMetricSpace := helperForProposition_1_24_completionPseudoMetricSpace (X := X))
    (helperForProposition_1_24_completionDist_eq_zero (X := X))

/-  Proposition 1.24: Let `(X,d)` be a metric space. Define `X̄` as the set of equivalence classes
of Cauchy sequences in `X`, where two Cauchy sequences `(x_n)` and `(y_n)` are equivalent if
`d(x_n,y_n) → 0` as `n → ∞`. For classes `[(x_n)], [(y_n)] ∈ X̄`, define
`d_{X̄}([(x_n)],[(y_n)]) := lim_{n→∞} d(x_n,y_n)`. Then `d_{X̄}` is well-defined and
`(X̄, d_{X̄})` is a metric space. -/

example : @recovered_56 = @_root_.helperForProposition_1_24_completionMetricSpace := rfl
#print axioms recovered_56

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
  | solve | apply _root_.completionViaFormalLimitsDist_wellDefined_and_metricSpace <;> assumption

#print axioms recovered_57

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
  | solve | apply _root_.completionViaFormalLimitsDist_wellDefined <;> assumption

#print axioms recovered_58

noncomputable instance recovered_59 (X : Type u) [MetricSpace X] :
    MetricSpace (CompletionViaFormalLimits X) :=
  helperForProposition_1_24_completionMetricSpace (X := X)

/-  Helper for Theorem 1.4: choose representatives for a sequence in the quotient. -/

example : @recovered_59 = @_root_.completionViaFormalLimitsMetricSpace := rfl
#print axioms recovered_59

lemma recovered_60 (X : Type u) [MetricSpace X]
    (u : ℕ → CompletionViaFormalLimits X) :
    ∃ x : ℕ → FormalLimit X,
      ∀ n, u n = Quotient.mk (FormalLimitSetoid (X := X)) (x n) := by
  first
  | exact _root_.helperForTheorem_1_4_chooseRepresentatives
  | solve | apply _root_.helperForTheorem_1_4_chooseRepresentatives <;> assumption

#print axioms recovered_60

lemma recovered_61 (X : Type u) [MetricSpace X]
    (z : FormalLimit X) {m : ℕ → ℕ} (hm : StrictMono m) :
    CauchySeq (fun n => z.1 (m n)) := by
  first
  | exact _root_.helperForTheorem_1_4_reindex_cauchy
  | solve | apply _root_.helperForTheorem_1_4_reindex_cauchy <;> assumption

#print axioms recovered_61

lemma recovered_62 (X : Type u) [MetricSpace X]
    (z : FormalLimit X) {m : ℕ → ℕ} (hm : StrictMono m) :
    FormalLimitRel (X := X) z
      ⟨fun n => z.1 (m n), helperForTheorem_1_4_reindex_cauchy (X := X) z hm⟩ := by
  first
  | exact _root_.helperForTheorem_1_4_equiv_reindex
  | solve | apply _root_.helperForTheorem_1_4_equiv_reindex <;> assumption

#print axioms recovered_62

lemma recovered_63 (X : Type u) [MetricSpace X]
    {x y : FormalLimit X} {r : ℝ}
    (h : helperForProposition_1_24_formalLimitDist (X := X) x y < r) :
    ∃ N, ∀ n ≥ N, dist (x.1 n) (y.1 n) < r := by
  first
  | exact _root_.helperForTheorem_1_4_eventually_dist_lt
  | solve | apply _root_.helperForTheorem_1_4_eventually_dist_lt <;> assumption

#print axioms recovered_63

lemma recovered_64 (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, (1 / 2 : ℝ) ^ (n + 2) < ε := by
  first
  | exact _root_.helperForTheorem_1_4_pow_eventually_lt
  | solve | apply _root_.helperForTheorem_1_4_pow_eventually_lt <;> assumption

#print axioms recovered_64

lemma recovered_65 (X : Type u) [MetricSpace X]
    (u : ℕ → CompletionViaFormalLimits X) (hu : CauchySeq u) :
    ∃ m : ℕ → ℕ, StrictMono m ∧
      ∀ n, dist (u (m n)) (u (m (n + 1))) < (1 / 2 : ℝ) ^ (n + 2) := by
  first
  | exact _root_.helperForTheorem_1_4_cauchySeq_subseq_geometric
  | solve | apply _root_.helperForTheorem_1_4_cauchySeq_subseq_geometric <;> assumption

#print axioms recovered_65

lemma recovered_66 (X : Type u) [MetricSpace X]
    {u : ℕ → CompletionViaFormalLimits X} {m : ℕ → ℕ}
    {x : ℕ → FormalLimit X}
    (hx : ∀ n, u (m n) = Quotient.mk (FormalLimitSetoid (X := X)) (x n))
    (hsmall : ∀ n, dist (u (m n)) (u (m (n + 1))) < (1 / 2 : ℝ) ^ (n + 2)) :
    ∃ k : ℕ → ℕ, Monotone k ∧
      (∀ n, ∀ j ≥ k n, dist ((x n).1 j) ((x (n + 1)).1 j) < (1 / 2 : ℝ) ^ (n + 2)) ∧
      (∀ n, ∀ j ≥ k n,
        dist ((x (n + 1)).1 (k n)) ((x (n + 1)).1 j) < (1 / 2 : ℝ) ^ (n + 2)) := by
  first
  | exact _root_.helperForTheorem_1_4_diagonal_index
  | solve | apply _root_.helperForTheorem_1_4_diagonal_index <;> assumption

#print axioms recovered_66

lemma recovered_67 (X : Type u) [MetricSpace X]
    {x : ℕ → FormalLimit X} {k : ℕ → ℕ} (hkmono : Monotone k)
    (hA : ∀ n, ∀ j ≥ k n,
      dist ((x n).1 j) ((x (n + 1)).1 j) < (1 / 2 : ℝ) ^ (n + 2))
    (hB : ∀ n, ∀ j ≥ k n,
      dist ((x (n + 1)).1 (k n)) ((x (n + 1)).1 j) < (1 / 2 : ℝ) ^ (n + 2)) :
    CauchySeq (fun n => (x n).1 (k n)) := by
  first
  | exact _root_.helperForTheorem_1_4_diagonal_cauchy
  | solve | apply _root_.helperForTheorem_1_4_diagonal_cauchy <;> assumption

#print axioms recovered_67

lemma recovered_68 {X : Type u} [MetricSpace X]
    {u : ℕ → X} (hu : CauchySeq u) {m : ℕ → ℕ} (hm : StrictMono m) {a : X}
    (hsub : Tendsto (fun n => u (m n)) atTop (nhds a)) :
    Tendsto u atTop (nhds a) := by
  first
  | exact _root_.helperForTheorem_1_4_tendsto_of_cauchy_of_subseq
  | solve | apply _root_.helperForTheorem_1_4_tendsto_of_cauchy_of_subseq <;> assumption

#print axioms recovered_68
end Section04
end Chap01



end Recovery_F_2c11bcdec8d7287f8204689e

import Lean
import Mathlib
import Analysis2_Tao_2022.Chap01.section01_part1
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_461e180b651a40035699c29b



section Chap01
section Section01

/-  Theorem 1.1: summing `(-a i) * b i` gives the negative of the sum of `a i * b i`. -/

lemma recovered_0 (n : ℕ) (a b : Fin n → ℝ) :
    Finset.univ.sum (fun i : Fin n => (-a i) * b i) =
      - Finset.univ.sum (fun i : Fin n => a i * b i) := by
  first
  | exact _root_.sum_neg_mul_eq_neg_sum_mul
  | solve | apply _root_.sum_neg_mul_eq_neg_sum_mul <;> assumption

#print axioms recovered_0

lemma recovered_1 (n : ℕ) (a : Fin n → ℝ) :
    Finset.univ.sum (fun i : Fin n => (-a i) ^ (2 : ℕ)) =
      Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ)) := by
  first
  | exact _root_.sum_neg_sq_eq_sum_sq
  | solve | apply _root_.sum_neg_sq_eq_sum_sq <;> assumption

#print axioms recovered_1

lemma recovered_2 (n : ℕ) (a b : Fin n → ℝ) :
    Finset.univ.sum (fun i : Fin n => a i * b i) ≤
      Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) *
        Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ))) := by
  first
  | exact _root_.cauchySchwarz_sum_mul_upper
  | solve | apply _root_.cauchySchwarz_sum_mul_upper <;> assumption

#print axioms recovered_2

lemma recovered_3 (n : ℕ) (a b : Fin n → ℝ) :
    -(Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) *
        Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ)))) ≤
      Finset.univ.sum (fun i : Fin n => a i * b i) := by
  first
  | exact _root_.cauchySchwarz_sum_mul_lower
  | solve | apply _root_.cauchySchwarz_sum_mul_lower <;> assumption

#print axioms recovered_3

lemma recovered_4 (n : ℕ) (a b : Fin n → ℝ) :
    |Finset.univ.sum (fun i : Fin n => a i * b i)| ≤
      Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) *
        Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ))) := by
  first
  | exact _root_.cauchySchwarz_abs_sum_mul
  | solve | apply _root_.cauchySchwarz_abs_sum_mul <;> assumption

#print axioms recovered_4

theorem recovered_5 (n : ℕ) (hn : 1 ≤ n) (a b : Fin n → ℝ) :
    |Finset.univ.sum (fun i : Fin n => a i * b i)| ≤
      Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) *
        Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ))) := by
  first
  | exact _root_.cauchySchwarz_fin_sum_real
  | solve | apply _root_.cauchySchwarz_fin_sum_real <;> assumption

#print axioms recovered_5

lemma recovered_6 (n : ℕ) (a b : Fin n → ℝ) :
    Finset.univ.sum (fun i : Fin n => (a i + b i) ^ (2 : ℕ)) =
      Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ)) +
        Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ)) +
        2 * Finset.univ.sum (fun i : Fin n => a i * b i) := by
  first
  | exact _root_.helperForTheorem_1_2_sum_add_sq
  | solve | apply _root_.helperForTheorem_1_2_sum_add_sq <;> assumption

#print axioms recovered_6

lemma recovered_7 (n : ℕ) (a b : Fin n → ℝ) :
    Finset.univ.sum (fun i : Fin n => (a i + b i) ^ (2 : ℕ)) ≤
      (Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) +
        Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ)))) ^ (2 : ℕ) := by
  first
  | exact _root_.helperForTheorem_1_2_sum_add_sq_le_rhs_sq
  | solve | apply _root_.helperForTheorem_1_2_sum_add_sq_le_rhs_sq <;> assumption

#print axioms recovered_7

theorem recovered_8 (n : ℕ) (hn : 1 ≤ n) (a b : Fin n → ℝ) :
    Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i + b i) ^ (2 : ℕ))) ≤
      Real.sqrt (Finset.univ.sum (fun i : Fin n => (a i) ^ (2 : ℕ))) +
        Real.sqrt (Finset.univ.sum (fun i : Fin n => (b i) ^ (2 : ℕ))) := by
  first
  | exact _root_.triangle_inequality_euclidean_norm_fin
  | solve | apply _root_.triangle_inequality_euclidean_norm_fin <;> assumption

#print axioms recovered_8

def recovered_9 (x : Nat -> Real) (m : Nat) (x0 : Real) : Prop :=
  ∀ ε > 0, ∃ N ≥ m, ∀ n ≥ N, |x0 - x n| ≤ ε

/-  Definition 1.2: the distance function on `ℝ`. -/

example : @recovered_9 = @_root_.RealSeqConvergesFrom := rfl
#print axioms recovered_9

abbrev recovered_10 (x y : ℝ) : ℝ := dist x y

/-  Lemma 1.1: a real sequence starting at `m` converges to `x` iff
`lim_{n→∞} d(x_n,x)=0`, where `d(a,b)=|a-b|` is the usual metric on `ℝ`. -/

example : @recovered_10 = @_root_.realDist := rfl
#print axioms recovered_10

lemma recovered_11 (m : Nat) (x : Nat → Real) (x0 : Real) :
    RealSeqConvergesFrom x m x0 ↔
      RealSeqConvergesFrom (fun n => realDist (x n) x0) m 0 := by
  first
  | exact _root_.realSeqConvergesFrom_iff_realDist_tendsto_zero
  | solve | apply _root_.realSeqConvergesFrom_iff_realDist_tendsto_zero <;> assumption

#print axioms recovered_11


lemma recovered_13 {X : Type*} {d : X → X → ℝ}
    (hself : ∀ x, d x x = 0) (himp : ∀ x y, d x y = 0 → x = y) :
    ∀ x y, d x y = 0 ↔ x = y := by
  first
  | exact _root_.eq_zero_iff_of_self_of_eq_zero_imp
  | solve | apply _root_.eq_zero_iff_of_self_of_eq_zero_imp <;> assumption

#print axioms recovered_13

lemma recovered_14 {X : Type*} {d : X → X → ℝ}
    (hiff : ∀ x y, d x y = 0 ↔ x = y) : ∀ x, d x x = 0 := by
  first
  | exact _root_.self_of_eq_zero_iff
  | solve | apply _root_.self_of_eq_zero_iff <;> assumption

#print axioms recovered_14

lemma recovered_15 {X : Type*} {d : X → X → ℝ}
    (hiff : ∀ x y, d x y = 0 ↔ x = y) : ∀ x y, d x y = 0 → x = y := by
  first
  | exact _root_.eq_of_eq_zero_of_eq_zero_iff
  | solve | apply _root_.eq_of_eq_zero_of_eq_zero_iff <;> assumption

#print axioms recovered_15

lemma recovered_16 {X : Type*} {d : X → X → ℝ} :
    ((∀ x, d x x = 0) ∧ (∀ x y, d x y = 0 → x = y)) ↔
      (∀ x y, d x y = 0 ↔ x = y) := by
  first
  | exact _root_.proposition_1_1
  | solve | apply _root_.proposition_1_1 <;> assumption

#print axioms recovered_16

lemma recovered_17 {X : Type*} [MetricSpace X] :
    TaoMetricAxioms (fun x y : X => dist x y) := by
  first
  | exact _root_.metricAxioms_dist
  | solve | apply _root_.metricAxioms_dist <;> assumption

#print axioms recovered_17

lemma recovered_18 : TaoMetricAxioms (fun x y : ℝ => realDist x y) := by
  first
  | exact _root_.metricAxioms_realDist
  | solve | apply _root_.metricAxioms_realDist <;> assumption

#print axioms recovered_18

lemma TaoMetricAxioms.recovered_19 {X : Type*} {d : X → X → ℝ} (h : TaoMetricAxioms d) (x : X) :
    d x x = 0 := by
  first
  | exact _root_.TaoMetricAxioms.self
  | solve | apply _root_.TaoMetricAxioms.self <;> assumption

#print axioms TaoMetricAxioms.recovered_19

lemma recovered_20 (x y : ℝ) : realDist x y = |x - y| := by
  first
  | exact _root_.realDist_eq_abs_sub
  | solve | apply _root_.realDist_eq_abs_sub <;> assumption

#print axioms recovered_20

lemma recovered_21 (x y : ℝ) : |x - y| = realDist x y := by
  first
  | exact _root_.abs_sub_eq_realDist
  | solve | apply _root_.abs_sub_eq_realDist <;> assumption

#print axioms recovered_21

def recovered_22 (x y : ℝ) : ℝ := |x - y|

/-  The standard metric agrees with `realDist` on `ℝ`. -/

example : @recovered_22 = @_root_.standardMetric := rfl
#print axioms recovered_22

lemma recovered_23 (x y : ℝ) : standardMetric x y = realDist x y := by
  first
  | exact _root_.standardMetric_eq_realDist
  | solve | apply _root_.standardMetric_eq_realDist <;> assumption

#print axioms recovered_23

lemma recovered_24 : TaoMetricAxioms (fun x y : ℝ => standardMetric x y) := by
  first
  | exact _root_.metricAxioms_standardMetric
  | solve | apply _root_.metricAxioms_standardMetric <;> assumption

#print axioms recovered_24

def recovered_25 {X : Type*} [MetricSpace X] (Y : Set X) :
    Subtype Y → Subtype Y → ℝ :=
  fun y1 y2 => dist (y1 : X) (y2 : X)

/-  The metric space structure on a subset induced by the ambient metric. -/

example : @recovered_25 = @_root_.inducedMetric := rfl
#print axioms recovered_25

abbrev recovered_26 {X : Type*} [MetricSpace X] (Y : Set X) :
    MetricSpace (Subtype Y) :=
  inferInstance

/-  Definition 1.6: for `n ≥ 1`, the Euclidean (ℓ^2) metric on `ℝ^n` is `d_{ℓ^2}(x,y) = √(∑ i, (x i - y i)^2)`; the metric space `(ℝ^n, d_{ℓ^2})` is called Euclidean space of dimension `n`. -/

example : @recovered_26 = @_root_.subspaceMetricSpace := rfl
#print axioms recovered_26

noncomputable abbrev recovered_27 (n : ℕ) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
  dist

/-  Definition 1.7: for `n ≥ 1`, the taxicab (ℓ^1) metric on `ℝ^n` is
`d_{ℓ^1}(x,y) = ∑ i, |x i - y i|`, where `x = (x_1, ..., x_n)` and
`y = (y_1, ..., y_n)`. -/

example : @recovered_27 = @_root_.euclideanMetric := rfl
#print axioms recovered_27

def recovered_28 (n : ℕ) (x y : Fin n → ℝ) : ℝ :=
  Finset.univ.sum (fun i => |x i - y i|)

/-  The ℓ^2 distance on `ℝ^n` given by `sqrt (∑ i, |x i - y i|^2)`. -/

example : @recovered_28 = @_root_.taxicabMetric := rfl
#print axioms recovered_28

noncomputable def recovered_29 (n : ℕ) (x y : Fin n → ℝ) : ℝ :=
  Real.sqrt (Finset.univ.sum (fun i => |x i - y i| ^ (2 : ℕ)))

/-  Proposition 1.2: the sum of squares of `|x i - y i|` is bounded by the square of the sum. -/

example : @recovered_29 = @_root_.l2Distance := rfl
#print axioms recovered_29

lemma recovered_30 (n : ℕ) (x y : Fin n → ℝ) :
    (Finset.univ.sum (fun i => |x i - y i| ^ (2 : ℕ))) ≤
      (Finset.univ.sum (fun i => |x i - y i|)) ^ (2 : ℕ) := by
  first
  | exact _root_.sum_abs_sub_sq_le_sq_sum_abs_sub
  | solve | apply _root_.sum_abs_sub_sq_le_sq_sum_abs_sub <;> assumption

#print axioms recovered_30

lemma recovered_31 (n : ℕ) (x y : Fin n → ℝ) :
    l2Distance n x y ≤ taxicabMetric n x y := by
  first
  | exact _root_.l2Distance_le_taxicabMetric
  | solve | apply _root_.l2Distance_le_taxicabMetric <;> assumption

#print axioms recovered_31

lemma recovered_32 (n : ℕ) (x y : Fin n → ℝ) :
    taxicabMetric n x y ≤ Real.sqrt (n : ℝ) * l2Distance n x y := by
  first
  | exact _root_.taxicabMetric_le_sqrt_n_mul_l2Distance
  | solve | apply _root_.taxicabMetric_le_sqrt_n_mul_l2Distance <;> assumption

#print axioms recovered_32

theorem recovered_33
    (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → ℝ) :
    l2Distance n x y ≤ taxicabMetric n x y ∧
      taxicabMetric n x y ≤ Real.sqrt (n : ℝ) * l2Distance n x y := by
  first
  | exact _root_.l2Distance_le_l1Distance_le_sqrt_n_l2Distance
  | solve | apply _root_.l2Distance_le_l1Distance_le_sqrt_n_l2Distance <;> assumption

#print axioms recovered_33

noncomputable def recovered_34 (n : ℕ) (x y : Fin n → ℝ) : ℝ :=
  sSup (Set.range (fun i : Fin n => |x i - y i|))

/-  Proposition 1.3: the range of coordinate differences is nonempty when `n ≥ 1`. -/

example : @recovered_34 = @_root_.supNormMetric := rfl
#print axioms recovered_34

lemma recovered_35 (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → ℝ) :
    (Set.range (fun i : Fin n => |x i - y i|)).Nonempty := by
  first
  | exact _root_.prop_1_3_range_abs_sub_nonempty
  | solve | apply _root_.prop_1_3_range_abs_sub_nonempty <;> assumption

#print axioms recovered_35

lemma recovered_36 (n : ℕ) (x y : Fin n → ℝ) :
    BddAbove (Set.range (fun i : Fin n => |x i - y i|)) := by
  first
  | exact _root_.prop_1_3_bddAbove_range_abs_sub
  | solve | apply _root_.prop_1_3_bddAbove_range_abs_sub <;> assumption

#print axioms recovered_36

lemma recovered_37 (n : ℕ) (x y : Fin n → ℝ) :
    ∀ i : Fin n, |x i - y i| ≤ supNormMetric n x y := by
  first
  | exact _root_.prop_1_3_abs_sub_le_supNormMetric
  | solve | apply _root_.prop_1_3_abs_sub_le_supNormMetric <;> assumption

#print axioms recovered_37

lemma recovered_38 (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → ℝ) :
    0 ≤ supNormMetric n x y := by
  first
  | exact _root_.prop_1_3_supNormMetric_nonneg
  | solve | apply _root_.prop_1_3_supNormMetric_nonneg <;> assumption

#print axioms recovered_38

lemma recovered_39 (n : ℕ) (x y : Fin n → ℝ) :
    ∀ i : Fin n, |x i - y i| ≤ l2Distance n x y := by
  first
  | exact _root_.prop_1_3_abs_sub_le_l2Distance
  | solve | apply _root_.prop_1_3_abs_sub_le_l2Distance <;> assumption

#print axioms recovered_39

lemma recovered_40
    (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → ℝ) :
    l2Distance n x y ≤ Real.sqrt (n : ℝ) * supNormMetric n x y := by
  first
  | exact _root_.prop_1_3_l2Distance_le_sqrt_n_mul_supNormMetric
  | solve | apply _root_.prop_1_3_l2Distance_le_sqrt_n_mul_supNormMetric <;> assumption

#print axioms recovered_40

theorem recovered_41
    (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → ℝ) :
    (1 / Real.sqrt (n : ℝ)) * l2Distance n x y ≤ supNormMetric n x y ∧
      supNormMetric n x y ≤ l2Distance n x y := by
  first
  | exact _root_.one_div_sqrt_n_l2Distance_le_supNormMetric_le_l2Distance
  | solve | apply _root_.one_div_sqrt_n_l2Distance_le_supNormMetric_le_l2Distance <;> assumption

#print axioms recovered_41

def recovered_42 {X : Type*} [MetricSpace X]
    (x : ℤ → X) (m : ℤ) (x0 : X) : Prop :=
  ∀ ε > 0, ∃ N ≥ m, ∀ n ≥ N, dist (x n) x0 ≤ ε

/-  Proposition 1.4: if a sequence in a metric space converges to `x0` from index `m`,
then any tail starting at `m' ≥ m` also converges to `x0`. -/

example : @recovered_42 = @_root_.MetricSeqConvergesFrom := rfl
#print axioms recovered_42

theorem recovered_43 {X : Type*} [MetricSpace X]
    (x : ℤ → X) (m : ℤ) (x0 : X) :
    MetricSeqConvergesFrom x m x0 → ∀ m' ≥ m, MetricSeqConvergesFrom x m' x0 := by
  first
  | exact _root_.tail_converges_of_converges
  | solve | apply _root_.tail_converges_of_converges <;> assumption

#print axioms recovered_43

def recovered_44 {X : Type*} (d : X → X → ℝ)
    (x : ℕ → X) (m : ℕ) (x0 : X) : Prop :=
  ∀ ε > 0, ∃ N ≥ m, ∀ n ≥ N, d (x n) x0 ≤ ε

/-  Proposition 1.5: transfer convergence when one distance is pointwise bounded by another. -/

example : @recovered_44 = @_root_.SeqConvergesFromWith := rfl
#print axioms recovered_44

lemma recovered_45 {X : Type*} {d1 d2 : X → X → ℝ}
    {x : ℕ → X} {m : ℕ} {x0 : X} (h : ∀ u v, d1 u v ≤ d2 u v) :
    SeqConvergesFromWith d2 x m x0 → SeqConvergesFromWith d1 x m x0 := by
  first
  | exact _root_.seqConvergesFromWith_of_le
  | solve | apply _root_.seqConvergesFromWith_of_le <;> assumption

#print axioms recovered_45

lemma recovered_46 {X : Type*} {d1 d2 : X → X → ℝ}
    {x : ℕ → X} {m : ℕ} {x0 : X} {C : ℝ} (hC : 0 < C)
    (h : ∀ u v, d1 u v ≤ C * d2 u v) :
    SeqConvergesFromWith d2 x m x0 → SeqConvergesFromWith d1 x m x0 := by
  first
  | exact _root_.seqConvergesFromWith_of_le_mul
  | solve | apply _root_.seqConvergesFromWith_of_le_mul <;> assumption

#print axioms recovered_46

lemma recovered_47 (n : ℕ) (m : ℕ) {P : Fin n → ℕ → Prop}
    (h : ∀ j : Fin n, ∃ Nj ≥ m, ∀ k ≥ Nj, P j k) :
    ∃ N ≥ m, ∀ k ≥ N, ∀ j : Fin n, P j k := by
  first
  | exact _root_.exists_uniform_index_forall_fin
  | solve | apply _root_.exists_uniform_index_forall_fin <;> assumption

#print axioms recovered_47

theorem recovered_48
    (n : ℕ) (m : ℕ) (x : ℕ → Fin n → ℝ) (x0 : Fin n → ℝ) :
    (SeqConvergesFromWith (l2Distance n) x m x0 ↔
      SeqConvergesFromWith (taxicabMetric n) x m x0) ∧
    (SeqConvergesFromWith (taxicabMetric n) x m x0 ↔
      SeqConvergesFromWith (supNormMetric n) x m x0) ∧
    (SeqConvergesFromWith (supNormMetric n) x m x0 ↔
      ∀ j : Fin n, RealSeqConvergesFrom (fun k => x k j) m (x0 j)) := by
  first
  | exact _root_.equiv_l1_l2_linf_convergence_Rn
  | solve | apply _root_.equiv_l1_l2_linf_convergence_Rn <;> assumption

#print axioms recovered_48

noncomputable def recovered_49 {X : Type*} (a b : X) : ℝ :=
  @ite ℝ (a = b) (Classical.decEq (α := X) a b) 0 1

/-  Proposition 1.6: in the discrete metric, the bound `≤ 1/2` forces equality. -/

example : @recovered_49 = @_root_.discreteMetric := rfl
#print axioms recovered_49

lemma recovered_50 {X : Type*} (a b : X) :
    discreteMetric (X := X) a b ≤ (1 / 2 : ℝ) ↔ a = b := by
  first
  | exact _root_.discreteMetric_le_one_half_iff_eq
  | solve | apply _root_.discreteMetric_le_one_half_iff_eq <;> assumption

#print axioms recovered_50

lemma recovered_51 {X : Type*} (x : ℕ → X) (m : ℕ) (x0 : X) :
    SeqConvergesFromWith (discreteMetric (X := X)) x m x0 →
      ∃ N ≥ m, ∀ n ≥ N, x n = x0 := by
  first
  | exact _root_.discreteMetric_eventually_eq_of_converges
  | solve | apply _root_.discreteMetric_eventually_eq_of_converges <;> assumption

#print axioms recovered_51

lemma recovered_52 {X : Type*} (x : ℕ → X) (m : ℕ) (x0 : X) :
    (∃ N ≥ m, ∀ n ≥ N, x n = x0) →
      SeqConvergesFromWith (discreteMetric (X := X)) x m x0 := by
  first
  | exact _root_.discreteMetric_converges_of_eventually_eq
  | solve | apply _root_.discreteMetric_converges_of_eventually_eq <;> assumption

#print axioms recovered_52

theorem recovered_53 {X : Type*}
    (x : ℕ → X) (m : ℕ) (x0 : X) :
    SeqConvergesFromWith (discreteMetric (X := X)) x m x0 ↔
      ∃ N ≥ m, ∀ n ≥ N, x n = x0 := by
  first
  | exact _root_.discreteMetric_converges_iff_eventually_eq
  | solve | apply _root_.discreteMetric_converges_iff_eventually_eq <;> assumption

#print axioms recovered_53

theorem recovered_54 {X : Type*} [MetricSpace X]
    (x : ℕ → X) (m : ℕ) (x0 x1 : X) :
    SeqConvergesFromWith (d := dist) x m x0 →
      SeqConvergesFromWith (d := dist) x m x1 →
      x0 = x1 := by
  first
  | exact _root_.metric_limit_unique
  | solve | apply _root_.metric_limit_unique <;> assumption

#print axioms recovered_54

theorem recovered_55 {X : Type*} {d : X → X → ℝ}
    (hd : TaoMetricAxioms d) {f : X → X} (hf : Function.Bijective f) :
    TaoMetricAxioms (fun x y => d (f x) (f y)) := by
  first
  | exact _root_.metricAxioms_comp_bijective
  | solve | apply _root_.metricAxioms_comp_bijective <;> assumption

#print axioms recovered_55

lemma recovered_56 :
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  first
  | exact _root_.zero_mem_Icc_zero_one_and_one_mem_Icc_zero_one
  | solve | apply _root_.zero_mem_Icc_zero_one_and_one_mem_Icc_zero_one <;> assumption

#print axioms recovered_56

noncomputable def recovered_57 :
    {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1} → {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1} :=
  fun x =>
    if _ : (x : ℝ) = 0 then
      ⟨1, (zero_mem_Icc_zero_one_and_one_mem_Icc_zero_one).2⟩
    else if _ : (x : ℝ) = 1 then
      ⟨0, (zero_mem_Icc_zero_one_and_one_mem_Icc_zero_one).1⟩
    else
      x

/-  Proposition 1.9 (prop:1.9): the metric `d'(x,y)=|f(x)-f(y)|` on the closed
unit interval induced by `swapEndpointsOnUnitInterval`. -/

example : @recovered_57 = @_root_.swapEndpointsOnUnitInterval := rfl
#print axioms recovered_57

noncomputable def recovered_58
    (x y : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1}) : ℝ :=
  |(swapEndpointsOnUnitInterval x : ℝ) - (swapEndpointsOnUnitInterval y : ℝ)|

/-  Proposition 1.9 (prop:1.9): `1/n` lies in `[0,1]` for positive `n`. -/

example : @recovered_58 = @_root_.swapEndpointsMetric := rfl
#print axioms recovered_58

lemma recovered_59 (n : ℕ) (hn : n ≠ 0) :
    ((1 : ℝ) / (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  first
  | exact _root_.one_div_mem_Icc_zero_one_of_nat_pos
  | solve | apply _root_.one_div_mem_Icc_zero_one_of_nat_pos <;> assumption

#print axioms recovered_59
end Section01
end Chap01



end Recovery_F_461e180b651a40035699c29b

import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section03
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_d81f2adad520c0f0106436c5



section Chap07
section Section03

section

universe u

variable (X : Type u) [PseudoMetricSpace X]

/-  Definition 7.3.1. A sequence in a metric space `(X, d)` is a function
`x : ℕ → X`, written `xₙ` for its terms and `{xₙ}` for the whole sequence. It is
bounded if there exists `p ∈ X` and `B ∈ ℝ` such that `dist p (xₙ) ≤ B` for all
`n`. Equivalently, the image set `{xₙ : n ∈ ℕ}` is bounded. A subsequence of
`{xₙ}` is any sequence of the form `{x_{n_k}}` where `n_{k+1} > n_k` for all
`k`. -/

def recovered_0 (X : Type u) : Type u :=
  ℕ → X


example : @recovered_0 = @_root_.MetricSequence := rfl
#print axioms recovered_0
variable {X}

/-  A sequence is bounded when all of its terms lie in a ball of finite radius
around some point of the space. -/

def recovered_1 (x : MetricSequence X) : Prop :=
  ∃ p : X, ∃ B : ℝ, ∀ n, dist p (x n) ≤ B

/-  A bounded sequence's range lies in a closed ball. -/

example : @recovered_1 = @_root_.MetricBoundedSequence := rfl
#print axioms recovered_1

lemma recovered_2 (x : MetricSequence X) :
    MetricBoundedSequence (X := X) x →
      ∃ p B, Set.range x ⊆ Metric.closedBall p B := by
  first
  | exact _root_.range_subset_closedBall_of_boundedSequence
  | solve | apply _root_.range_subset_closedBall_of_boundedSequence <;> assumption

#print axioms recovered_2

lemma recovered_3 (x : MetricSequence X) :
    Bornology.IsBounded (Set.range x) → MetricBoundedSequence (X := X) x := by
  first
  | exact _root_.metricBoundedSequence_of_isBounded_range
  | solve | apply _root_.metricBoundedSequence_of_isBounded_range <;> assumption

#print axioms recovered_3

theorem recovered_4 (x : MetricSequence X) :
    MetricBoundedSequence (X := X) x ↔ Bornology.IsBounded (Set.range x) := by
  first
  | exact _root_.metricBoundedSequence_iff_isBounded_range
  | solve | apply _root_.metricBoundedSequence_iff_isBounded_range <;> assumption

#print axioms recovered_4

def recovered_5 (y x : MetricSequence X) : Prop :=
  ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ k, y k = x (n k)

/-  Definition 7.3.2. A sequence `{xₙ}` in a metric space converges to a point
`p` if for every `ε > 0` there exists `M ∈ ℕ` such that `dist (xₙ) p < ε` for
all `n ≥ M`. In this case `p` is a limit of the sequence. -/

example : @recovered_5 = @_root_.IsMetricSubsequence := rfl
#print axioms recovered_5

def recovered_6 (x : MetricSequence X) (p : X) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, ∀ ⦃n⦄, M ≤ n → dist (x n) p < ε

/-  A sequence is convergent when it has a (not necessarily unique) limit. -/

example : @recovered_6 = @_root_.MetricConvergesTo := rfl
#print axioms recovered_6

def recovered_7 (x : MetricSequence X) : Prop :=
  ∃ p : X, MetricConvergesTo (X := X) x p

/-  The book's notion of convergence agrees with the usual filter convergence
of sequences. -/

example : @recovered_7 = @_root_.MetricConvergentSequence := rfl
#print axioms recovered_7

theorem recovered_8 (x : MetricSequence X) (p : X) :
    MetricConvergesTo (X := X) x p ↔ Filter.Tendsto x Filter.atTop (nhds p) := by
  first
  | exact _root_.metricConvergesTo_iff_tendsto
  | solve | apply _root_.metricConvergesTo_iff_tendsto <;> assumption

#print axioms recovered_8

def recovered_9 (x : MetricSequence X) : Prop :=
  ¬ MetricConvergentSequence (X := X) x

/-  Proposition 7.3.3. A convergent sequence in a metric space has a unique
limit. -/

example : @recovered_9 = @_root_.MetricDivergentSequence := rfl
#print axioms recovered_9

theorem recovered_10 {X : Type u} [MetricSpace X]
    {x : MetricSequence X} {p q : X} (hp : MetricConvergesTo (X := X) x p)
    (hq : MetricConvergesTo (X := X) x q) : p = q := by
  first
  | exact _root_.metricConvergentSequence_limit_unique
  | solve | apply _root_.metricConvergentSequence_limit_unique <;> assumption

#print axioms recovered_10

theorem recovered_11 {X : Type u} [PseudoMetricSpace X]
    {x : MetricSequence X} (hx : MetricConvergentSequence (X := X) x) :
    MetricBoundedSequence (X := X) x := by
  first
  | exact _root_.metricConvergentSequence_bounded
  | solve | apply _root_.metricConvergentSequence_bounded <;> assumption

#print axioms recovered_11

lemma recovered_12 {r : ℝ} (hr : 0 ≤ r) : dist r 0 = r := by
  first
  | exact _root_.real_dist_eq_self_of_nonneg
  | solve | apply _root_.real_dist_eq_self_of_nonneg <;> assumption

#print axioms recovered_12

lemma recovered_13 {X : Type u} [PseudoMetricSpace X]
    {x : MetricSequence X} {p : X} (hx : MetricConvergesTo (X := X) x p) :
    MetricConvergesTo (X := ℝ) (fun n => dist (x n) p) 0 := by
  first
  | exact _root_.metricConvergesTo_dist_to_zero
  | solve | apply _root_.metricConvergesTo_dist_to_zero <;> assumption

#print axioms recovered_13

lemma recovered_14 {X : Type u} [PseudoMetricSpace X]
    {x : MetricSequence X} {p : X} {a : ℕ → ℝ} (ha : ∀ n, dist (x n) p ≤ a n)
    (hat : Filter.Tendsto a Filter.atTop (nhds (0 : ℝ))) :
    MetricConvergesTo (X := X) x p := by
  first
  | exact _root_.metricConvergesTo_of_dist_le_of_tendsto
  | solve | apply _root_.metricConvergesTo_of_dist_le_of_tendsto <;> assumption

#print axioms recovered_14

theorem recovered_15 {X : Type u} [PseudoMetricSpace X]
    {x : MetricSequence X} {p : X} :
    MetricConvergesTo (X := X) x p ↔
      ∃ a : ℕ → ℝ, (∀ n, dist (x n) p ≤ a n) ∧
        Filter.Tendsto a Filter.atTop (nhds (0 : ℝ)) := by
  first
  | exact _root_.metricConvergesTo_iff_exists_distance_bound
  | solve | apply _root_.metricConvergesTo_iff_exists_distance_bound <;> assumption

#print axioms recovered_15

theorem recovered_16 {X : Type u} [PseudoMetricSpace X]
    {x y : MetricSequence X} {p : X} (hx : MetricConvergesTo (X := X) x p)
    (hy : IsMetricSubsequence (X := X) y x) :
    MetricConvergesTo (X := X) y p := by
  first
  | exact _root_.metricConvergesTo_subsequence
  | solve | apply _root_.metricConvergesTo_subsequence <;> assumption

#print axioms recovered_16

theorem recovered_17 {X : Type u} [PseudoMetricSpace X]
    {x : MetricSequence X} {p : X} {K : ℕ}
    (hx : MetricConvergesTo (X := X) (fun n => x (n + K.succ)) p) :
    MetricConvergesTo (X := X) x p := by
  first
  | exact _root_.metricConvergesTo_of_tail
  | solve | apply _root_.metricConvergesTo_of_tail <;> assumption

#print axioms recovered_17

lemma recovered_18 {a b : ℝ} (h k : C(Set.Icc a b, ℝ)) (x : Set.Icc a b) :
    dist (h x) (k x) ≤ dist h k := by
  first
  | exact _root_.dist_eval_le_sup
  | solve | apply _root_.dist_eval_le_sup <;> assumption

#print axioms recovered_18

lemma recovered_19 {a b : ℝ} (h k : C(Set.Icc a b, ℝ)) {ε : ℝ}
    (hε : 0 ≤ ε) (hpoint : ∀ x : Set.Icc a b, dist (h x) (k x) ≤ ε) :
    dist h k ≤ ε := by
  first
  | exact _root_.sup_norm_le_of_pointwise
  | solve | apply _root_.sup_norm_le_of_pointwise <;> assumption

#print axioms recovered_19

theorem recovered_20 {a b : ℝ}
    (f : MetricSequence C(Set.Icc a b, ℝ)) (g : C(Set.Icc a b, ℝ)) :
    (∀ ε > 0, ∃ M : ℕ, ∀ ⦃n⦄, M ≤ n → ∀ x : Set.Icc a b,
      dist (f n x) (g x) < ε) ↔
      MetricConvergesTo (X := C(Set.Icc a b, ℝ)) f g := by
  first
  | exact _root_.uniformConvergence_iff_convergesInSupMetric
  | solve | apply _root_.uniformConvergence_iff_convergesInSupMetric <;> assumption

#print axioms recovered_20

theorem recovered_21 {n : ℕ}
    (x : MetricSequence (EuclideanSpace ℝ (Fin n)))
    (l : EuclideanSpace ℝ (Fin n)) :
    MetricConvergesTo (X := EuclideanSpace ℝ (Fin n)) x l ↔
      ∀ k : Fin n, MetricConvergesTo (X := ℝ) (fun m => x m k) (l k) := by
  first
  | exact _root_.metricConvergesTo_euclidean_iff_coordinates
  | solve | apply _root_.metricConvergesTo_euclidean_iff_coordinates <;> assumption

#print axioms recovered_21

theorem recovered_22 {n : ℕ}
    (x : MetricSequence (EuclideanSpace ℝ (Fin n))) :
    MetricConvergentSequence (X := EuclideanSpace ℝ (Fin n)) x ↔
      ∀ k : Fin n, MetricConvergentSequence (X := ℝ) (fun m => x m k) := by
  first
  | exact _root_.convergent_euclidean_iff_coordinates
  | solve | apply _root_.convergent_euclidean_iff_coordinates <;> assumption

#print axioms recovered_22

lemma recovered_23 (z : MetricSequence ℂ) (x y : ℝ) :
    Filter.Tendsto z Filter.atTop (nhds (x + y * Complex.I)) ↔
      Filter.Tendsto (fun n => (z n).re) Filter.atTop (nhds x) ∧
        Filter.Tendsto (fun n => (z n).im) Filter.atTop (nhds y) := by
  first
  | exact _root_.tendsto_complex_iff_real_im
  | solve | apply _root_.tendsto_complex_iff_real_im <;> assumption

#print axioms recovered_23

theorem recovered_24 (z : MetricSequence ℂ) (x y : ℝ) :
    MetricConvergesTo (X := ℂ) z (x + y * Complex.I) ↔
      MetricConvergesTo (X := ℝ) (fun n => (z n).re) x ∧
        MetricConvergesTo (X := ℝ) (fun n => (z n).im) y := by
  first
  | exact _root_.metricConvergesTo_complex_iff_re_im
  | solve | apply _root_.metricConvergesTo_complex_iff_re_im <;> assumption

#print axioms recovered_24

lemma recovered_25 {x : MetricSequence X} {p : X} {U : Set X}
    (hx : MetricConvergesTo (X := X) x p) (hUopen : IsOpen U) (hpU : p ∈ U) :
    ∃ M : ℕ, ∀ ⦃n⦄, M ≤ n → x n ∈ U := by
  first
  | exact _root_.metricConvergesTo_eventually_mem_open
  | solve | apply _root_.metricConvergesTo_eventually_mem_open <;> assumption

#print axioms recovered_25

lemma recovered_26 {x : MetricSequence X} {p : X}
    (hx : ∀ {U : Set X}, IsOpen U → p ∈ U →
      ∃ M : ℕ, ∀ ⦃n⦄, M ≤ n → x n ∈ U) :
    Filter.Tendsto x Filter.atTop (nhds p) := by
  first
  | exact _root_.tendsto_of_eventually_mem_open
  | solve | apply _root_.tendsto_of_eventually_mem_open <;> assumption

#print axioms recovered_26

theorem recovered_27 {x : MetricSequence X} {p : X} :
    MetricConvergesTo (X := X) x p ↔
      ∀ {U : Set X}, IsOpen U → p ∈ U →
        ∃ M : ℕ, ∀ ⦃n⦄, M ≤ n → x n ∈ U := by
  first
  | exact _root_.metricConvergesTo_iff_eventually_mem_nhds
  | solve | apply _root_.metricConvergesTo_iff_eventually_mem_nhds <;> assumption

#print axioms recovered_27

theorem recovered_28 {X : Type u} [PseudoMetricSpace X] {E : Set X}
    (hE : IsClosed E) {x : MetricSequence X} (hx : ∀ n, x n ∈ E) {p : X}
    (hxlim : MetricConvergesTo (X := X) x p) : p ∈ E := by
  first
  | exact _root_.mem_closed_of_converges
  | solve | apply _root_.mem_closed_of_converges <;> assumption

#print axioms recovered_28

theorem recovered_29 {X : Type u} [PseudoMetricSpace X]
    {A : Set X} {p : X} :
    p ∈ closure A ↔ ∃ x : MetricSequence X,
      (∀ n, x n ∈ A) ∧ MetricConvergesTo (X := X) x p := by
  first
  | exact _root_.mem_closure_iff_metricConvergesTo_seq
  | solve | apply _root_.mem_closure_iff_metricConvergesTo_seq <;> assumption

#print axioms recovered_29
end

end Section03
end Chap07



end Recovery_F_d81f2adad520c0f0106436c5

import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section03
import ReasLib.Analysis.Complex.Topology
import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
import ReasLib.Analysis.MetricSpace.Sequence
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_d81f2adad520c0f0106436c5



section Chap07
section Section03

section

universe u

variable (X : Type u) [PseudoMetricSpace X]

                                                                         
                                                                                
                                                                               
                                                                            
                                                                            
       

def recovered_0 (X : Type u) : Type u :=
  ℕ → X


example : @recovered_0 = (by first | exact @_root_.MetricSequence | (apply _root_.MetricSequence <;> assumption) | (intros; apply _root_.MetricSequence <;> assumption)) := rfl
#print axioms recovered_0
abbrev MetricSequence (X : Type u) : Type u :=
  ℕ → X

variable {X}

                                                                              
                                  

def recovered_1 (x : MetricSequence X) : Prop :=
  ∃ p : X, ∃ B : ℝ, ∀ n, dist p (x n) ≤ B

                                                        

example : @recovered_1 = (by first | exact @_root_.MetricBoundedSequence | (apply _root_.MetricBoundedSequence <;> assumption) | (intros; apply _root_.MetricBoundedSequence <;> assumption)) := rfl
#print axioms recovered_1
abbrev MetricBoundedSequence (x : MetricSequence X) : Prop :=
  ∃ p : X, ∃ B : ℝ, ∀ n, dist p (x n) ≤ B

                                                        

lemma recovered_2 (x : MetricSequence X) :
    MetricBoundedSequence (X := X) x →
      ∃ p B, Set.range x ⊆ Metric.closedBall p B := by
  first
  | exact _root_.range_subset_closedBall_of_boundedSequence
  | exact _root_.range_subset_closedBall_of_boundedSequence (x := x)
  | solve | apply _root_.range_subset_closedBall_of_boundedSequence <;> assumption
  | solve | symm; apply _root_.range_subset_closedBall_of_boundedSequence <;> assumption

#print axioms recovered_2
alias «range_subset_closedBall_of_boundedSequence» := recovered_2

lemma recovered_3 (x : MetricSequence X) :
    Bornology.IsBounded (Set.range x) → MetricBoundedSequence (X := X) x := by
  first
  | exact _root_.metricBoundedSequence_of_isBounded_range
  | exact _root_.metricBoundedSequence_of_isBounded_range (x := x)
  | solve | apply _root_.metricBoundedSequence_of_isBounded_range <;> assumption
  | solve | symm; apply _root_.metricBoundedSequence_of_isBounded_range <;> assumption

#print axioms recovered_3
alias «metricBoundedSequence_of_isBounded_range» := recovered_3

theorem recovered_4 (x : MetricSequence X) :
    MetricBoundedSequence (X := X) x ↔ Bornology.IsBounded (Set.range x) := by
  first
  | exact _root_.metricBoundedSequence_iff_isBounded_range
  | exact _root_.metricBoundedSequence_iff_isBounded_range (x := x)
  | solve | apply _root_.metricBoundedSequence_iff_isBounded_range <;> assumption
  | solve | symm; apply _root_.metricBoundedSequence_iff_isBounded_range <;> assumption

#print axioms recovered_4
alias «metricBoundedSequence_iff_isBounded_range» := recovered_4

def recovered_5 (y x : MetricSequence X) : Prop :=
  ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ k, y k = x (n k)

                                                                              
                                                                             
                                                            

example : @recovered_5 = (by first | exact @_root_.IsMetricSubsequence | (apply _root_.IsMetricSubsequence <;> assumption) | (intros; apply _root_.IsMetricSubsequence <;> assumption)) := rfl
#print axioms recovered_5
abbrev IsMetricSubsequence (y x : MetricSequence X) : Prop :=
  ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ k, y k = x (n k)

                                                                              
                                                                             
                                                            

def recovered_6 (x : MetricSequence X) (p : X) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, ∀ ⦃n⦄, M ≤ n → dist (x n) p < ε

                                                                             

example : @recovered_6 = (by first | exact @_root_.MetricConvergesTo | (apply _root_.MetricConvergesTo <;> assumption) | (intros; apply _root_.MetricConvergesTo <;> assumption)) := rfl
#print axioms recovered_6
abbrev MetricConvergesTo (x : MetricSequence X) (p : X) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, ∀ ⦃n⦄, M ≤ n → dist (x n) p < ε

                                                                             

def recovered_7 (x : MetricSequence X) : Prop :=
  ∃ p : X, MetricConvergesTo (X := X) x p

                                                                             
                

example : @recovered_7 = (by first | exact @_root_.MetricConvergentSequence | (apply _root_.MetricConvergentSequence <;> assumption) | (intros; apply _root_.MetricConvergentSequence <;> assumption)) := rfl
#print axioms recovered_7
abbrev MetricConvergentSequence (x : MetricSequence X) : Prop :=
  ∃ p : X, MetricConvergesTo (X := X) x p

                                                                             
                

theorem recovered_8 (x : MetricSequence X) (p : X) :
    MetricConvergesTo (X := X) x p ↔ Filter.Tendsto x Filter.atTop (nhds p) := by
  first
  | exact _root_.metricConvergesTo_iff_tendsto
  | exact _root_.metricConvergesTo_iff_tendsto (x := x) (p := p)
  | solve | apply _root_.metricConvergesTo_iff_tendsto <;> assumption
  | solve | symm; apply _root_.metricConvergesTo_iff_tendsto <;> assumption

#print axioms recovered_8
alias «metricConvergesTo_iff_tendsto» := recovered_8

def recovered_9 (x : MetricSequence X) : Prop :=
  ¬ MetricConvergentSequence (X := X) x

                                                                           
         

example : @recovered_9 = (by first | exact @_root_.MetricDivergentSequence | (apply _root_.MetricDivergentSequence <;> assumption) | (intros; apply _root_.MetricDivergentSequence <;> assumption)) := rfl
#print axioms recovered_9
abbrev MetricDivergentSequence (x : MetricSequence X) : Prop :=
  ¬ MetricConvergentSequence (X := X) x

                                                                           
         

theorem recovered_10 {X : Type u} [MetricSpace X]
    {x : MetricSequence X} {p q : X} (hp : MetricConvergesTo (X := X) x p)
    (hq : MetricConvergesTo (X := X) x q) : p = q := by
  first
  | exact _root_.metricConvergentSequence_limit_unique
  | exact _root_.metricConvergentSequence_limit_unique (X := X) (x := x) (p := p) (q := q) (hp := hp) (hq := hq)
  | solve | apply _root_.metricConvergentSequence_limit_unique <;> assumption
  | solve | symm; apply _root_.metricConvergentSequence_limit_unique <;> assumption

#print axioms recovered_10
alias «metricConvergentSequence_limit_unique» := recovered_10

theorem recovered_11 {X : Type u} [PseudoMetricSpace X]
    {x : MetricSequence X} (hx : MetricConvergentSequence (X := X) x) :
    MetricBoundedSequence (X := X) x := by
  first
  | exact _root_.metricConvergentSequence_bounded
  | exact _root_.metricConvergentSequence_bounded (X := X) (x := x) (hx := hx)
  | solve | apply _root_.metricConvergentSequence_bounded <;> assumption
  | solve | symm; apply _root_.metricConvergentSequence_bounded <;> assumption

#print axioms recovered_11
alias «metricConvergentSequence_bounded» := recovered_11

lemma recovered_12 {r : ℝ} (hr : 0 ≤ r) : dist r 0 = r := by
  first
  | exact _root_.real_dist_eq_self_of_nonneg
  | exact _root_.real_dist_eq_self_of_nonneg (r := r) (hr := hr)
  | solve | apply _root_.real_dist_eq_self_of_nonneg <;> assumption
  | solve | symm; apply _root_.real_dist_eq_self_of_nonneg <;> assumption

#print axioms recovered_12
alias «real_dist_eq_self_of_nonneg» := recovered_12

lemma recovered_13 {X : Type u} [PseudoMetricSpace X]
    {x : MetricSequence X} {p : X} (hx : MetricConvergesTo (X := X) x p) :
    MetricConvergesTo (X := ℝ) (fun n => dist (x n) p) 0 := by
  first
  | exact _root_.metricConvergesTo_dist_to_zero
  | exact _root_.metricConvergesTo_dist_to_zero (X := X) (x := x) (p := p) (hx := hx)
  | solve | apply _root_.metricConvergesTo_dist_to_zero <;> assumption
  | solve | symm; apply _root_.metricConvergesTo_dist_to_zero <;> assumption

#print axioms recovered_13
alias «metricConvergesTo_dist_to_zero» := recovered_13

lemma recovered_14 {X : Type u} [PseudoMetricSpace X]
    {x : MetricSequence X} {p : X} {a : ℕ → ℝ} (ha : ∀ n, dist (x n) p ≤ a n)
    (hat : Filter.Tendsto a Filter.atTop (nhds (0 : ℝ))) :
    MetricConvergesTo (X := X) x p := by
  first
  | exact _root_.metricConvergesTo_of_dist_le_of_tendsto
  | exact _root_.metricConvergesTo_of_dist_le_of_tendsto (X := X) (x := x) (p := p) (a := a) (ha := ha) (hat := hat)
  | solve | apply _root_.metricConvergesTo_of_dist_le_of_tendsto <;> assumption
  | solve | symm; apply _root_.metricConvergesTo_of_dist_le_of_tendsto <;> assumption

#print axioms recovered_14
alias «metricConvergesTo_of_dist_le_of_tendsto» := recovered_14

theorem recovered_15 {X : Type u} [PseudoMetricSpace X]
    {x : MetricSequence X} {p : X} :
    MetricConvergesTo (X := X) x p ↔
      ∃ a : ℕ → ℝ, (∀ n, dist (x n) p ≤ a n) ∧
        Filter.Tendsto a Filter.atTop (nhds (0 : ℝ)) := by
  first
  | exact _root_.metricConvergesTo_iff_exists_distance_bound
  | exact _root_.metricConvergesTo_iff_exists_distance_bound (X := X) (x := x) (p := p)
  | solve | apply _root_.metricConvergesTo_iff_exists_distance_bound <;> assumption
  | solve | symm; apply _root_.metricConvergesTo_iff_exists_distance_bound <;> assumption

#print axioms recovered_15
alias «metricConvergesTo_iff_exists_distance_bound» := recovered_15

theorem recovered_16 {X : Type u} [PseudoMetricSpace X]
    {x y : MetricSequence X} {p : X} (hx : MetricConvergesTo (X := X) x p)
    (hy : IsMetricSubsequence (X := X) y x) :
    MetricConvergesTo (X := X) y p := by
  first
  | exact _root_.metricConvergesTo_subsequence
  | exact _root_.metricConvergesTo_subsequence (X := X) (x := x) (y := y) (p := p) (hx := hx) (hy := hy)
  | solve | apply _root_.metricConvergesTo_subsequence <;> assumption
  | solve | symm; apply _root_.metricConvergesTo_subsequence <;> assumption

#print axioms recovered_16
alias «metricConvergesTo_subsequence» := recovered_16

theorem recovered_17 {X : Type u} [PseudoMetricSpace X]
    {x : MetricSequence X} {p : X} {K : ℕ}
    (hx : MetricConvergesTo (X := X) (fun n => x (n + K.succ)) p) :
    MetricConvergesTo (X := X) x p := by
  first
  | exact _root_.metricConvergesTo_of_tail
  | exact _root_.metricConvergesTo_of_tail (X := X) (x := x) (p := p) (K := K) (hx := hx)
  | solve | apply _root_.metricConvergesTo_of_tail <;> assumption
  | solve | symm; apply _root_.metricConvergesTo_of_tail <;> assumption

#print axioms recovered_17
alias «metricConvergesTo_of_tail» := recovered_17

lemma recovered_18 {a b : ℝ} (h k : C(Set.Icc a b, ℝ)) (x : Set.Icc a b) :
    dist (h x) (k x) ≤ dist h k := by
  first
  | exact _root_.ContinuousMap.dist_apply_le_dist
  | exact _root_.ContinuousMap.dist_apply_le_dist (a := a) (b := b) (h := h) (k := k) (x := x)
  | solve | apply _root_.ContinuousMap.dist_apply_le_dist <;> assumption
  | solve | symm; apply _root_.ContinuousMap.dist_apply_le_dist <;> assumption

#print axioms recovered_18
alias «dist_eval_le_sup» := recovered_18

lemma recovered_19 {a b : ℝ} (h k : C(Set.Icc a b, ℝ)) {ε : ℝ}
    (hε : 0 ≤ ε) (hpoint : ∀ x : Set.Icc a b, dist (h x) (k x) ≤ ε) :
    dist h k ≤ ε := by
  have hpoint' : ∀ x : Set.Icc a b, ‖(h - k) x‖ ≤ ε := by
    intro x
    simpa [dist_eq_norm, sub_eq_add_neg] using hpoint x
  have hnorm : ‖h - k‖ ≤ ε :=
    (ContinuousMap.norm_le (f := h - k) hε).2 hpoint'
  simpa [dist_eq_norm] using hnorm

#print axioms recovered_19
alias «sup_norm_le_of_pointwise» := recovered_19

theorem recovered_20 {a b : ℝ}
    (f : MetricSequence C(Set.Icc a b, ℝ)) (g : C(Set.Icc a b, ℝ)) :
    (∀ ε > 0, ∃ M : ℕ, ∀ ⦃n⦄, M ≤ n → ∀ x : Set.Icc a b,
      dist (f n x) (g x) < ε) ↔
      MetricConvergesTo (X := C(Set.Icc a b, ℝ)) f g := by
  first
  | exact _root_.uniformConvergence_iff_convergesInSupMetric
  | exact _root_.uniformConvergence_iff_convergesInSupMetric (a := a) (b := b) (f := f) (g := g)
  | solve | apply _root_.uniformConvergence_iff_convergesInSupMetric <;> assumption
  | solve | symm; apply _root_.uniformConvergence_iff_convergesInSupMetric <;> assumption

#print axioms recovered_20
alias «uniformConvergence_iff_convergesInSupMetric» := recovered_20

theorem recovered_21 {n : ℕ}
    (x : MetricSequence (EuclideanSpace ℝ (Fin n)))
    (l : EuclideanSpace ℝ (Fin n)) :
    MetricConvergesTo (X := EuclideanSpace ℝ (Fin n)) x l ↔
      ∀ k : Fin n, MetricConvergesTo (X := ℝ) (fun m => x m k) (l k) := by
  first
  | exact _root_.metricConvergesTo_euclidean_iff_coordinates
  | exact _root_.metricConvergesTo_euclidean_iff_coordinates (n := n) (x := x) (l := l)
  | solve | apply _root_.metricConvergesTo_euclidean_iff_coordinates <;> assumption
  | solve | symm; apply _root_.metricConvergesTo_euclidean_iff_coordinates <;> assumption

#print axioms recovered_21
alias «metricConvergesTo_euclidean_iff_coordinates» := recovered_21

theorem recovered_22 {n : ℕ}
    (x : MetricSequence (EuclideanSpace ℝ (Fin n))) :
    MetricConvergentSequence (X := EuclideanSpace ℝ (Fin n)) x ↔
      ∀ k : Fin n, MetricConvergentSequence (X := ℝ) (fun m => x m k) := by
  first
  | exact _root_.convergent_euclidean_iff_coordinates
  | exact _root_.convergent_euclidean_iff_coordinates (n := n) (x := x)
  | solve | apply _root_.convergent_euclidean_iff_coordinates <;> assumption
  | solve | symm; apply _root_.convergent_euclidean_iff_coordinates <;> assumption

#print axioms recovered_22
alias «convergent_euclidean_iff_coordinates» := recovered_22

lemma recovered_23 (z : MetricSequence ℂ) (x y : ℝ) :
    Filter.Tendsto z Filter.atTop (nhds (x + y * Complex.I)) ↔
      Filter.Tendsto (fun n => (z n).re) Filter.atTop (nhds x) ∧
        Filter.Tendsto (fun n => (z n).im) Filter.atTop (nhds y) := by
  first
  | exact _root_.tendsto_complex_iff_real_im
  | exact _root_.tendsto_complex_iff_real_im (z := z) (x := x) (y := y)
  | solve | apply _root_.tendsto_complex_iff_real_im <;> assumption
  | solve | symm; apply _root_.tendsto_complex_iff_real_im <;> assumption

#print axioms recovered_23
alias «tendsto_complex_iff_real_im» := recovered_23

theorem recovered_24 (z : MetricSequence ℂ) (x y : ℝ) :
    MetricConvergesTo (X := ℂ) z (x + y * Complex.I) ↔
      MetricConvergesTo (X := ℝ) (fun n => (z n).re) x ∧
        MetricConvergesTo (X := ℝ) (fun n => (z n).im) y := by
  first
  | exact _root_.metricConvergesTo_complex_iff_re_im
  | exact _root_.metricConvergesTo_complex_iff_re_im (z := z) (x := x) (y := y)
  | solve | apply _root_.metricConvergesTo_complex_iff_re_im <;> assumption
  | solve | symm; apply _root_.metricConvergesTo_complex_iff_re_im <;> assumption

#print axioms recovered_24
alias «metricConvergesTo_complex_iff_re_im» := recovered_24

lemma recovered_25 {x : MetricSequence X} {p : X} {U : Set X}
    (hx : MetricConvergesTo (X := X) x p) (hUopen : IsOpen U) (hpU : p ∈ U) :
    ∃ M : ℕ, ∀ ⦃n⦄, M ≤ n → x n ∈ U := by
  first
  | exact _root_.metricConvergesTo_eventually_mem_open
  | exact _root_.metricConvergesTo_eventually_mem_open (x := x) (p := p) (U := U) (hx := hx) (hUopen := hUopen) (hpU := hpU)
  | solve | apply _root_.metricConvergesTo_eventually_mem_open <;> assumption
  | solve | symm; apply _root_.metricConvergesTo_eventually_mem_open <;> assumption

#print axioms recovered_25
alias «metricConvergesTo_eventually_mem_open» := recovered_25

lemma recovered_26 {x : MetricSequence X} {p : X}
    (hx : ∀ {U : Set X}, IsOpen U → p ∈ U →
      ∃ M : ℕ, ∀ ⦃n⦄, M ≤ n → x n ∈ U) :
    Filter.Tendsto x Filter.atTop (nhds p) := by
  first
  | exact _root_.tendsto_of_eventually_mem_open
  | exact _root_.tendsto_of_eventually_mem_open (x := x) (p := p) (hx := hx)
  | solve | apply _root_.tendsto_of_eventually_mem_open <;> assumption
  | solve | symm; apply _root_.tendsto_of_eventually_mem_open <;> assumption

#print axioms recovered_26
alias «tendsto_of_eventually_mem_open» := recovered_26

theorem recovered_27 {x : MetricSequence X} {p : X} :
    MetricConvergesTo (X := X) x p ↔
      ∀ {U : Set X}, IsOpen U → p ∈ U →
        ∃ M : ℕ, ∀ ⦃n⦄, M ≤ n → x n ∈ U := by
  first
  | exact _root_.metricConvergesTo_iff_eventually_mem_nhds
  | exact _root_.metricConvergesTo_iff_eventually_mem_nhds (x := x) (p := p)
  | solve | apply _root_.metricConvergesTo_iff_eventually_mem_nhds <;> assumption
  | solve | symm; apply _root_.metricConvergesTo_iff_eventually_mem_nhds <;> assumption

#print axioms recovered_27
alias «metricConvergesTo_iff_eventually_mem_nhds» := recovered_27

theorem recovered_28 {X : Type u} [PseudoMetricSpace X] {E : Set X}
    (hE : IsClosed E) {x : MetricSequence X} (hx : ∀ n, x n ∈ E) {p : X}
    (hxlim : MetricConvergesTo (X := X) x p) : p ∈ E := by
  first
  | exact _root_.mem_closed_of_converges
  | exact _root_.mem_closed_of_converges (X := X) (E := E) (hE := hE) (x := x) (hx := hx) (p := p) (hxlim := hxlim)
  | solve | apply _root_.mem_closed_of_converges <;> assumption
  | solve | symm; apply _root_.mem_closed_of_converges <;> assumption

#print axioms recovered_28
alias «mem_closed_of_converges» := recovered_28

theorem recovered_29 {X : Type u} [PseudoMetricSpace X]
    {A : Set X} {p : X} :
    p ∈ closure A ↔ ∃ x : MetricSequence X,
      (∀ n, x n ∈ A) ∧ MetricConvergesTo (X := X) x p := by
  first
  | exact _root_.mem_closure_iff_metricConvergesTo_seq
  | exact _root_.mem_closure_iff_metricConvergesTo_seq (X := X) (A := A) (p := p)
  | solve | apply _root_.mem_closure_iff_metricConvergesTo_seq <;> assumption
  | solve | symm; apply _root_.mem_closure_iff_metricConvergesTo_seq <;> assumption

#print axioms recovered_29
alias «mem_closure_iff_metricConvergesTo_seq» := recovered_29
end

end Section03
end Chap07



end Recovery_F_d81f2adad520c0f0106436c5

import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section04
import ReasLib.Analysis.MetricSpace.Compact
import ReasLib.Analysis.MetricSpace.Discrete
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_eebb16097b0053a7de92f59e



universe u v

section Chap07
section Section04

section

open Filter

variable (X : Type u) [PseudoMetricSpace X]

                                                                            
                                                                         
              

def recovered_0 (x : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, ∀ ⦃n k : ℕ⦄, M ≤ n → M ≤ k → dist (x n) (x k) < ε


example : @recovered_0 = (by first | exact @_root_.MetricCauchySequence | (apply _root_.MetricCauchySequence <;> assumption) | (intros; apply _root_.MetricCauchySequence <;> assumption)) := rfl
#print axioms recovered_0
abbrev MetricCauchySequence (x : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, ∀ ⦃n k : ℕ⦄, M ≤ n → M ≤ k → dist (x n) (x k) < ε

variable {X}

                                                                          
                               

theorem recovered_1 (x : ℕ → X) :
    MetricCauchySequence (X := X) x ↔ CauchySeq x := by
  first
  | exact _root_.metricCauchySequence_iff_cauchySeq
  | exact _root_.metricCauchySequence_iff_cauchySeq (x := x)
  | solve | apply _root_.metricCauchySequence_iff_cauchySeq <;> assumption
  | solve | symm; apply _root_.metricCauchySequence_iff_cauchySeq <;> assumption

#print axioms recovered_1
alias «metricCauchySequence_iff_cauchySeq» := recovered_1

lemma recovered_2 {x : ℕ → X} {l : X}
    (hx : Tendsto x atTop (nhds l)) : MetricCauchySequence (X := X) x := by
  first
  | exact _root_.metricCauchySequence_of_tendsto
  | exact _root_.metricCauchySequence_of_tendsto (x := x) (l := l) (hx := hx)
  | solve | apply _root_.metricCauchySequence_of_tendsto <;> assumption
  | solve | symm; apply _root_.metricCauchySequence_of_tendsto <;> assumption

#print axioms recovered_2
alias «metricCauchySequence_of_tendsto» := recovered_2
end

section

open Filter

variable (X : Type u) [PseudoMetricSpace X]

                                                                             
                                                     

def recovered_3 : Prop :=
  ∀ x : ℕ → X, MetricCauchySequence (X := X) x → ∃ l : X, Tendsto x atTop (nhds l)

                                                                              
                                        

example : @recovered_3 = (by first | exact @_root_.metricCauchyCompleteSpace | (apply _root_.metricCauchyCompleteSpace <;> assumption) | (intros; apply _root_.metricCauchyCompleteSpace <;> assumption)) := rfl
#print axioms recovered_3
abbrev metricCauchyCompleteSpace : Prop :=
  ∀ x : ℕ → X, MetricCauchySequence (X := X) x → ∃ l : X, Tendsto x atTop (nhds l)

                                                                              
                                        

theorem recovered_4 :
    metricCauchyCompleteSpace (X := X) ↔ CompleteSpace X := by
  first
  | exact _root_.metricCauchyCompleteSpace_iff_completeSpace
  | solve | apply _root_.metricCauchyCompleteSpace_iff_completeSpace <;> assumption
  | solve | symm; apply _root_.metricCauchyCompleteSpace_iff_completeSpace <;> assumption

#print axioms recovered_4
alias «metricCauchyCompleteSpace_iff_completeSpace» := recovered_4
end

                                                                    
                   

lemma recovered_5 (n : ℕ) :
    metricCauchyCompleteSpace (X := EuclideanSpace ℝ (Fin n)) := by
  first
  | exact _root_.metricCauchyCompleteSpace_euclideanSpace
  | exact _root_.metricCauchyCompleteSpace_euclideanSpace (n := n)
  | solve | apply _root_.metricCauchyCompleteSpace_euclideanSpace <;> assumption
  | solve | symm; apply _root_.metricCauchyCompleteSpace_euclideanSpace <;> assumption

#print axioms recovered_5
alias «metricCauchyCompleteSpace_euclideanSpace» := recovered_5

instance recovered_6 (n : ℕ) :
    CompleteSpace (EuclideanSpace ℝ (Fin n)) := by
  infer_instance

                                                                              
                                                                      
            

example : @recovered_6 = (by first | exact @_root_.PiLp.completeSpace | (apply _root_.PiLp.completeSpace <;> assumption) | (intros; apply _root_.PiLp.completeSpace <;> assumption)) := rfl
#print axioms recovered_6
noncomputable abbrev instCompleteSpace_realEuclideanSpace := @recovered_6

instance recovered_7 (a b : ℝ) :
    CompleteSpace (ContinuousMap (Set.Icc a b) ℝ) := by
  infer_instance

                                                                           
                                                         

example : @recovered_7 = (by first | exact @_root_.ContinuousMap.instCompleteSpaceOfCompactlyCoherentSpace | (apply _root_.ContinuousMap.instCompleteSpaceOfCompactlyCoherentSpace <;> assumption) | (intros; apply _root_.ContinuousMap.instCompleteSpaceOfCompactlyCoherentSpace <;> assumption)) := rfl
#print axioms recovered_7
noncomputable abbrev instCompleteSpace_continuousMap_interval := @recovered_7

instance recovered_8 {X : Type u} [PseudoMetricSpace X]
    [CompleteSpace X] {E : Set X} (hE : IsClosed E) : CompleteSpace E := by
  have hcomp : IsComplete E := hE.isComplete
  exact (completeSpace_coe_iff_isComplete (s := E)).2 hcomp


example : @recovered_8 = (by first | exact @_root_.IsClosed.completeSpace_coe | (apply _root_.IsClosed.completeSpace_coe <;> assumption) | (intros; apply _root_.IsClosed.completeSpace_coe <;> assumption)) := rfl
#print axioms recovered_8
noncomputable abbrev instCompleteSpace_closed_subset := @recovered_8
section

variable (X : Type u) [PseudoMetricSpace X]

                                                                          
                                              

def recovered_9 (K : Set X) : Prop :=
  ∀ (ι : Type u) (U : ι → Set X), (∀ i, IsOpen (U i)) →
    K ⊆ ⋃ i, U i → ∃ t : Finset ι, K ⊆ ⋃ i ∈ t, U i


example : @recovered_9 = (by first | exact @_root_.compactCoverProperty | (apply _root_.compactCoverProperty <;> assumption) | (intros; apply _root_.compactCoverProperty <;> assumption)) := rfl
#print axioms recovered_9
abbrev compactCoverProperty (K : Set X) : Prop :=
  ∀ (ι : Type u) (U : ι → Set X), (∀ i, IsOpen (U i)) →
    K ⊆ ⋃ i, U i → ∃ t : Finset ι, K ⊆ ⋃ i ∈ t, U i

variable {X}

                                                                               

theorem recovered_10 {K : Set X} :
    compactCoverProperty (X := X) K ↔ IsCompact K := by
  first
  | exact _root_.compactCoverProperty_iff_isCompact
  | exact _root_.compactCoverProperty_iff_isCompact (K := K)
  | solve | apply _root_.compactCoverProperty_iff_isCompact <;> assumption
  | solve | symm; apply _root_.compactCoverProperty_iff_isCompact <;> assumption

#print axioms recovered_10
alias «compactCoverProperty_iff_isCompact» := recovered_10
end

                                                                           
                                                                        
                              

theorem recovered_11 : ¬ IsCompact (Set.univ : Set ℝ) := by
  first
  | exact _root_.noncompact_univ
  | solve | apply _root_.noncompact_univ <;> assumption
  | solve | symm; apply _root_.noncompact_univ <;> assumption

#print axioms recovered_11
alias «real_univ_not_compact» := recovered_11

theorem recovered_12 : ¬ IsCompact (Set.Ioo (0 : ℝ) 1) := by
  first
  | exact _root_.real_Ioo_zero_one_not_compact
  | solve | apply _root_.real_Ioo_zero_one_not_compact <;> assumption
  | solve | symm; apply _root_.real_Ioo_zero_one_not_compact <;> assumption

#print axioms recovered_12
alias «real_Ioo_zero_one_not_compact» := recovered_12

theorem recovered_13 : IsCompact ({0} : Set ℝ) := by
  first
  | exact _root_.isCompact_singleton
  | solve | apply _root_.isCompact_singleton <;> assumption
  | solve | symm; apply _root_.isCompact_singleton <;> assumption

#print axioms recovered_13
alias «real_singleton_zero_compact» := recovered_13
open Filter
open scoped Topology


lemma recovered_14 {X : Type u} [PseudoMetricSpace X] [T2Space X]
    {K : Set X} (hK : IsCompact K) : IsClosed K := by
  first
  | exact _root_.IsCompact.isClosed
  | exact _root_.IsCompact.isClosed (X := X) (K := K) (hK := hK)
  | solve | apply _root_.IsCompact.isClosed <;> assumption
  | solve | symm; apply _root_.IsCompact.isClosed <;> assumption

#print axioms recovered_14
alias «compact_isClosed» := recovered_14

lemma recovered_15 {X : Type u} [PseudoMetricSpace X]
    {K : Set X} (hK : IsCompact K) : Bornology.IsBounded K := by
  first
  | exact _root_.IsCompact.isBounded
  | exact _root_.IsCompact.isBounded (X := X) (K := K) (hK := hK)
  | solve | apply _root_.IsCompact.isBounded <;> assumption
  | solve | symm; apply _root_.IsCompact.isBounded <;> assumption

#print axioms recovered_15
alias «compact_isBounded» := recovered_15

theorem recovered_16 {X : Type u} [PseudoMetricSpace X]
    [T2Space X]
    {K : Set X} (hK : IsCompact K) : IsClosed K ∧ Bornology.IsBounded K := by
  first
  | exact _root_.IsCompact.isClosed_and_isBounded
  | exact _root_.IsCompact.isClosed_and_isBounded (X := X) (K := K) (hK := hK)
  | solve | apply _root_.IsCompact.isClosed_and_isBounded <;> assumption
  | solve | symm; apply _root_.IsCompact.isClosed_and_isBounded <;> assumption

#print axioms recovered_16
alias «compact_isClosed_and_bounded» := recovered_16

lemma recovered_17 {X : Type u} [PseudoMetricSpace X] {K : Set X}
    (hseq : ∀ u : ℕ → X, (∀ n, u n ∈ K) →
      ∃ l ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 l))
    {I : Type v} (U : I → Set X) (hUopen : ∀ i, IsOpen (U i))
    (hcover : K ⊆ ⋃ i, U i) :
    ∃ δ > 0, ∀ x ∈ K, ∃ i : I, Metric.ball x δ ⊆ U i := by
  first
  | exact _root_.IsSeqCompact.lebesgue_number_lemma
  | exact _root_.IsSeqCompact.lebesgue_number_lemma (X := X) (K := K) (hseq := hseq) (I := I) (U := U) (hUopen := hUopen) (hcover := hcover)
  | solve | apply _root_.IsSeqCompact.lebesgue_number_lemma <;> assumption
  | solve | symm; apply _root_.IsSeqCompact.lebesgue_number_lemma <;> assumption

#print axioms recovered_17
alias «lebesgue_covering_lemma» := recovered_17

theorem recovered_18 {X : Type u} [PseudoMetricSpace X]
    {K : Set X} : IsCompact K ↔ IsSeqCompact K := by
  first
  | exact _root_.isCompact_iff_isSeqCompact
  | exact _root_.isCompact_iff_isSeqCompact (X := X) (K := K)
  | solve | apply _root_.isCompact_iff_isSeqCompact <;> assumption
  | solve | symm; apply _root_.isCompact_iff_isSeqCompact <;> assumption

#print axioms recovered_18
alias «compact_iff_isSeqCompact» := recovered_18

theorem recovered_19 (a b : ℝ) :
    IsSeqCompact (Set.Icc a b) := by
  simpa using
    (isCompact_Icc : IsCompact (Set.Icc a b)).isSeqCompact

#print axioms recovered_19
alias «real_interval_isSeqCompact» := recovered_19

theorem recovered_20 {X : Type u} [PseudoMetricSpace X]
    {K E : Set X} (hK : IsCompact K) (hE : IsClosed E) (hEK : E ⊆ K) :
    IsCompact E := by
  first
  | exact _root_.IsCompact.of_isClosed_subset
  | exact _root_.IsCompact.of_isClosed_subset (X := X) (K := K) (E := E) (hK := hK) (hE := hE) (hEK := hEK)
  | solve | apply _root_.IsCompact.of_isClosed_subset <;> assumption
  | solve | symm; apply _root_.IsCompact.of_isClosed_subset <;> assumption

#print axioms recovered_20
alias «compact_of_closed_subset» := recovered_20

theorem recovered_21 {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hclosed : IsClosed K) (hbounded : Bornology.IsBounded K) :
    IsCompact K := by
  first
  | exact _root_.Metric.isCompact_of_isClosed_isBounded
  | exact _root_.Metric.isCompact_of_isClosed_isBounded (n := n) (K := K) (hclosed := hclosed) (hbounded := hbounded)
  | solve | apply _root_.Metric.isCompact_of_isClosed_isBounded <;> assumption
  | solve | symm; apply _root_.Metric.isCompact_of_isClosed_isBounded <;> assumption

#print axioms recovered_21
alias «heineBorel_closed_bounded» := recovered_21
section

variable {X : Type u} [PseudoMetricSpace X] [DecidableEq X]
variable (hdiscrete : ∀ x y : X, dist x y = (if x = y then 0 else 1))
variable (hXinf : Infinite X)


lemma recovered_22
    (hdiscrete : ∀ x y : X, dist x y = (if x = y then 0 else 1))
    {x y : X} :
    dist x y < 1 ↔ x = y := by
  first
  | exact _root_.discreteMetric_dist_lt_one_iff_eq
  | exact _root_.discreteMetric_dist_lt_one_iff_eq (hdiscrete := hdiscrete) (x := x) (y := y)
  | solve | apply _root_.discreteMetric_dist_lt_one_iff_eq <;> assumption
  | solve | symm; apply _root_.discreteMetric_dist_lt_one_iff_eq <;> assumption

#print axioms recovered_22
alias «discreteMetric_dist_lt_one_iff_eq» := recovered_22

lemma recovered_23
    (hdiscrete : ∀ x y : X, dist x y = (if x = y then 0 else 1))
    (x : X) {r : ℝ}
    (hrpos : 0 < r) (hrle : r ≤ 1) :
    Metric.ball x r = ({x} : Set X) := by
  first
  | exact _root_.discreteMetric_ball_eq_singleton
  | exact _root_.discreteMetric_ball_eq_singleton (hdiscrete := hdiscrete) (x := x) (r := r) (hrpos := hrpos) (hrle := hrle)
  | solve | apply _root_.discreteMetric_ball_eq_singleton <;> assumption
  | solve | symm; apply _root_.discreteMetric_ball_eq_singleton <;> assumption

#print axioms recovered_23
alias «discreteMetric_ball_eq_singleton» := recovered_23

lemma recovered_24
    (hdiscrete : ∀ x y : X, dist x y = (if x = y then 0 else 1))
    (u : ℕ → X)
    (hu : CauchySeq u) :
    ∃ x0, u =ᶠ[atTop] fun _ => x0 := by
  first
  | exact _root_.discreteMetric_cauchySeq_eventually_const
  | exact _root_.discreteMetric_cauchySeq_eventually_const (hdiscrete := hdiscrete) (u := u) (hu := hu)
  | solve | apply _root_.discreteMetric_cauchySeq_eventually_const <;> assumption
  | solve | symm; apply _root_.discreteMetric_cauchySeq_eventually_const <;> assumption

#print axioms recovered_24
alias «discreteMetric_cauchySeq_eventually_const» := recovered_24

theorem recovered_25
    (hdiscrete : ∀ x y : X, dist x y = (if x = y then 0 else 1)) :
    CompleteSpace X := by
  first
  | exact _root_.discreteMetric_complete
  | exact _root_.discreteMetric_complete (hdiscrete := hdiscrete)
  | solve | apply _root_.discreteMetric_complete <;> assumption
  | solve | symm; apply _root_.discreteMetric_complete <;> assumption

#print axioms recovered_25
alias «discreteMetric_complete» := recovered_25

theorem recovered_26
    (hdiscrete : ∀ x y : X, dist x y = (if x = y then 0 else 1))
    (hXinf : Infinite X) (K : Set X) :
    IsClosed K ∧ Bornology.IsBounded K := by
  first
  | exact _root_.discreteMetric_closed_and_bounded
  | exact _root_.discreteMetric_closed_and_bounded (hdiscrete := hdiscrete) (hXinf := hXinf) (K := K)
  | solve | apply _root_.discreteMetric_closed_and_bounded <;> assumption
  | solve | symm; apply _root_.discreteMetric_closed_and_bounded <;> assumption

#print axioms recovered_26
alias «discreteMetric_closed_and_bounded» := recovered_26

theorem recovered_27
    (hdiscrete : ∀ x y : X, dist x y = (if x = y then 0 else 1))
    (K : Set X) :
    IsCompact K ↔ Set.Finite K := by
  first
  | exact _root_.discreteMetric_compact_iff_finite
  | exact _root_.discreteMetric_compact_iff_finite (hdiscrete := hdiscrete) (K := K)
  | solve | apply _root_.discreteMetric_compact_iff_finite <;> assumption
  | solve | symm; apply _root_.discreteMetric_compact_iff_finite <;> assumption

#print axioms recovered_27
alias «discreteMetric_compact_iff_finite» := recovered_27

theorem recovered_28
    (hdiscrete : ∀ x y : X, dist x y = (if x = y then 0 else 1))
    (K : Set X)
    {I : Type v} (U : I → Set X) (hUopen : ∀ i, IsOpen (U i))
    (hcover : K ⊆ ⋃ i, U i) :
    ∀ x ∈ K, ∃ i : I, Metric.ball x (1 / 2 : ℝ) ⊆ U i := by
  first
  | exact _root_.discreteMetric_lebesgue_covering
  | exact _root_.discreteMetric_lebesgue_covering (hdiscrete := hdiscrete) (K := K) (I := I) (U := U) (hUopen := hUopen) (hcover := hcover)
  | solve | apply _root_.discreteMetric_lebesgue_covering <;> assumption
  | solve | symm; apply _root_.discreteMetric_lebesgue_covering <;> assumption

#print axioms recovered_28
alias «discreteMetric_lebesgue_covering» := recovered_28
end

end Section04
end Chap07



end Recovery_F_eebb16097b0053a7de92f59e

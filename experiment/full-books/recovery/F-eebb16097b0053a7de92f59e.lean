import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section04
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

/-  Definition 7.4.1. A sequence `{xₙ}` in a metric space is Cauchy when for
every `ε > 0` there exists `M ∈ ℕ` such that `dist (xₙ) (xₖ) < ε` for all
`n, k ≥ M`. -/

def recovered_0 (x : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, ∀ ⦃n k : ℕ⦄, M ≤ n → M ≤ k → dist (x n) (x k) < ε


example : @recovered_0 = @_root_.MetricCauchySequence := rfl
#print axioms recovered_0
variable {X}

/-  The book's notion of a Cauchy sequence agrees with the standard filter
based definition in mathlib. -/

theorem recovered_1 (x : ℕ → X) :
    MetricCauchySequence (X := X) x ↔ CauchySeq x := by
  first
  | exact _root_.metricCauchySequence_iff_cauchySeq
  | solve | apply _root_.metricCauchySequence_iff_cauchySeq <;> assumption

#print axioms recovered_1

lemma recovered_2 {x : ℕ → X} {l : X}
    (hx : Tendsto x atTop (nhds l)) : MetricCauchySequence (X := X) x := by
  first
  | exact _root_.metricCauchySequence_of_tendsto
  | solve | apply _root_.metricCauchySequence_of_tendsto <;> assumption

#print axioms recovered_2
end

section

open Filter

variable (X : Type u) [PseudoMetricSpace X]

/-  Definition 7.4.3. A metric space is complete (Cauchy-complete) when every
Cauchy sequence converges to a point of the space. -/

def recovered_3 : Prop :=
  ∀ x : ℕ → X, MetricCauchySequence (X := X) x → ∃ l : X, Tendsto x atTop (nhds l)

/-  The book's sequential notion of completeness is equivalent to the standard
`CompleteSpace` typeclass in mathlib. -/

example : @recovered_3 = @_root_.metricCauchyCompleteSpace := rfl
#print axioms recovered_3

theorem recovered_4 :
    metricCauchyCompleteSpace (X := X) ↔ CompleteSpace X := by
  first
  | exact _root_.metricCauchyCompleteSpace_iff_completeSpace
  | solve | apply _root_.metricCauchyCompleteSpace_iff_completeSpace <;> assumption

#print axioms recovered_4
end

/-  Proposition 7.4.4 (sequential version). Every Cauchy sequence in
`ℝ^n` converges. -/

lemma recovered_5 (n : ℕ) :
    metricCauchyCompleteSpace (X := EuclideanSpace ℝ (Fin n)) := by
  first
  | exact _root_.metricCauchyCompleteSpace_euclideanSpace
  | solve | apply _root_.metricCauchyCompleteSpace_euclideanSpace <;> assumption

#print axioms recovered_5

instance recovered_6 (n : ℕ) :
    CompleteSpace (EuclideanSpace ℝ (Fin n)) := by
  infer_instance

/-  Proposition 7.4.5. The metric space of continuous real-valued functions on
the closed interval `[a,b]`, equipped with the uniform norm metric, is
complete. -/

example : @recovered_6 = @_root_.instCompleteSpace_realEuclideanSpace := rfl
#print axioms recovered_6

instance recovered_7 (a b : ℝ) :
    CompleteSpace (ContinuousMap (Set.Icc a b) ℝ) := by
  infer_instance

/-  Proposition 7.4.6. If `(X,d)` is a complete metric space and `E ⊆ X` is
closed, then `E` is complete with the subspace metric. -/

example : @recovered_7 = @_root_.instCompleteSpace_continuousMap_interval := rfl
#print axioms recovered_7

instance recovered_8 {X : Type u} [PseudoMetricSpace X]
    [CompleteSpace X] {E : Set X} (hE : IsClosed E) : CompleteSpace E := by
  have hcomp : IsComplete E := hE.isComplete
  exact (completeSpace_coe_iff_isComplete (s := E)).2 hcomp


example : @recovered_8 = @_root_.instCompleteSpace_closed_subset := rfl
#print axioms recovered_8
section

variable (X : Type u) [PseudoMetricSpace X]

/-  Definition 7.4.7. A subset `K` of a metric space is compact when every
open cover of `K` admits a finite subcover. -/

def recovered_9 (K : Set X) : Prop :=
  ∀ (ι : Type u) (U : ι → Set X), (∀ i, IsOpen (U i)) →
    K ⊆ ⋃ i, U i → ∃ t : Finset ι, K ⊆ ⋃ i ∈ t, U i


example : @recovered_9 = @_root_.compactCoverProperty := rfl
#print axioms recovered_9
variable {X}

/-  The book's finite-subcover compactness property agrees with `IsCompact`. -/

theorem recovered_10 {K : Set X} :
    compactCoverProperty (X := X) K ↔ IsCompact K := by
  first
  | exact _root_.compactCoverProperty_iff_isCompact
  | solve | apply _root_.compactCoverProperty_iff_isCompact <;> assumption

#print axioms recovered_10
end

/-  Example 7.4.8. In `ℝ` with the standard metric: (i) the whole space `ℝ`
is not compact; (ii) the open interval `(0,1)` is not compact; (iii) the
singleton `{0}` is compact. -/

theorem recovered_11 : ¬ IsCompact (Set.univ : Set ℝ) := by
  first
  | exact _root_.real_univ_not_compact
  | solve | apply _root_.real_univ_not_compact <;> assumption

#print axioms recovered_11

theorem recovered_12 : ¬ IsCompact (Set.Ioo (0 : ℝ) 1) := by
  first
  | exact _root_.real_Ioo_zero_one_not_compact
  | solve | apply _root_.real_Ioo_zero_one_not_compact <;> assumption

#print axioms recovered_12

theorem recovered_13 : IsCompact ({0} : Set ℝ) := by
  first
  | exact _root_.real_singleton_zero_compact
  | solve | apply _root_.real_singleton_zero_compact <;> assumption

#print axioms recovered_13
open Filter
open scoped Topology


lemma recovered_14 {X : Type u} [PseudoMetricSpace X] [T2Space X]
    {K : Set X} (hK : IsCompact K) : IsClosed K := by
  first
  | exact _root_.compact_isClosed
  | solve | apply _root_.compact_isClosed <;> assumption

#print axioms recovered_14

lemma recovered_15 {X : Type u} [PseudoMetricSpace X]
    {K : Set X} (hK : IsCompact K) : Bornology.IsBounded K := by
  first
  | exact _root_.compact_isBounded
  | solve | apply _root_.compact_isBounded <;> assumption

#print axioms recovered_15

theorem recovered_16 {X : Type u} [PseudoMetricSpace X]
    [T2Space X]
    {K : Set X} (hK : IsCompact K) : IsClosed K ∧ Bornology.IsBounded K := by
  first
  | exact _root_.compact_isClosed_and_bounded
  | solve | apply _root_.compact_isClosed_and_bounded <;> assumption

#print axioms recovered_16

lemma recovered_17 {X : Type u} [PseudoMetricSpace X] {K : Set X}
    (hseq : ∀ u : ℕ → X, (∀ n, u n ∈ K) →
      ∃ l ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 l))
    {I : Type v} (U : I → Set X) (hUopen : ∀ i, IsOpen (U i))
    (hcover : K ⊆ ⋃ i, U i) :
    ∃ δ > 0, ∀ x ∈ K, ∃ i : I, Metric.ball x δ ⊆ U i := by
  first
  | exact _root_.lebesgue_covering_lemma
  | solve | apply _root_.lebesgue_covering_lemma <;> assumption

#print axioms recovered_17

theorem recovered_18 {X : Type u} [PseudoMetricSpace X]
    {K : Set X} : IsCompact K ↔ IsSeqCompact K := by
  first
  | exact _root_.compact_iff_isSeqCompact
  | solve | apply _root_.compact_iff_isSeqCompact <;> assumption

#print axioms recovered_18

theorem recovered_19 (a b : ℝ) :
    IsSeqCompact (Set.Icc a b) := by
  first
  | exact _root_.real_interval_isSeqCompact
  | solve | apply _root_.real_interval_isSeqCompact <;> assumption

#print axioms recovered_19

theorem recovered_20 {X : Type u} [PseudoMetricSpace X]
    {K E : Set X} (hK : IsCompact K) (hE : IsClosed E) (hEK : E ⊆ K) :
    IsCompact E := by
  first
  | exact _root_.compact_of_closed_subset
  | solve | apply _root_.compact_of_closed_subset <;> assumption

#print axioms recovered_20

theorem recovered_21 {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hclosed : IsClosed K) (hbounded : Bornology.IsBounded K) :
    IsCompact K := by
  first
  | exact _root_.heineBorel_closed_bounded
  | solve | apply _root_.heineBorel_closed_bounded <;> assumption

#print axioms recovered_21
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
  | solve | apply _root_.discreteMetric_dist_lt_one_iff_eq <;> assumption

#print axioms recovered_22

lemma recovered_23
    (hdiscrete : ∀ x y : X, dist x y = (if x = y then 0 else 1))
    (x : X) {r : ℝ}
    (hrpos : 0 < r) (hrle : r ≤ 1) :
    Metric.ball x r = ({x} : Set X) := by
  first
  | exact _root_.discreteMetric_ball_eq_singleton
  | solve | apply _root_.discreteMetric_ball_eq_singleton <;> assumption

#print axioms recovered_23

lemma recovered_24
    (hdiscrete : ∀ x y : X, dist x y = (if x = y then 0 else 1))
    (u : ℕ → X)
    (hu : CauchySeq u) :
    ∃ x0, u =ᶠ[atTop] fun _ => x0 := by
  first
  | exact _root_.discreteMetric_cauchySeq_eventually_const
  | solve | apply _root_.discreteMetric_cauchySeq_eventually_const <;> assumption

#print axioms recovered_24

theorem recovered_25
    (hdiscrete : ∀ x y : X, dist x y = (if x = y then 0 else 1)) :
    CompleteSpace X := by
  first
  | exact _root_.discreteMetric_complete
  | solve | apply _root_.discreteMetric_complete <;> assumption

#print axioms recovered_25

theorem recovered_26
    (hdiscrete : ∀ x y : X, dist x y = (if x = y then 0 else 1))
    (hXinf : Infinite X) (K : Set X) :
    IsClosed K ∧ Bornology.IsBounded K := by
  first
  | exact _root_.discreteMetric_closed_and_bounded
  | solve | apply _root_.discreteMetric_closed_and_bounded <;> assumption

#print axioms recovered_26

theorem recovered_27
    (hdiscrete : ∀ x y : X, dist x y = (if x = y then 0 else 1))
    (K : Set X) :
    IsCompact K ↔ Set.Finite K := by
  first
  | exact _root_.discreteMetric_compact_iff_finite
  | solve | apply _root_.discreteMetric_compact_iff_finite <;> assumption

#print axioms recovered_27

theorem recovered_28
    (hdiscrete : ∀ x y : X, dist x y = (if x = y then 0 else 1))
    (K : Set X)
    {I : Type v} (U : I → Set X) (hUopen : ∀ i, IsOpen (U i))
    (hcover : K ⊆ ⋃ i, U i) :
    ∀ x ∈ K, ∃ i : I, Metric.ball x (1 / 2 : ℝ) ⊆ U i := by
  first
  | exact _root_.discreteMetric_lebesgue_covering
  | solve | apply _root_.discreteMetric_lebesgue_covering <;> assumption

#print axioms recovered_28
end

end Section04
end Chap07



end Recovery_F_eebb16097b0053a7de92f59e

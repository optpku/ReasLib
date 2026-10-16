import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap05.section02_part6
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_7e6828b252783896507f1c4a







open Filter Topology
open scoped Matrix
open scoped BigOperators
open scoped Pointwise

section Chap05
section Section02

/-  On a degenerate interval, the upper/lower Darboux gap is zero. -/

lemma recovered_0 {a : ℝ} {h : ℝ → ℝ} :
    ∀ ε > 0, ∃ P : IntervalPartition a a,
      upperDarbouxSum h P - lowerDarbouxSum h P < ε := by
  first
  | exact _root_.upper_lower_gap_degenerate_interval
  | solve | apply _root_.upper_lower_gap_degenerate_interval <;> assumption

#print axioms recovered_0

lemma recovered_1 {a b c : ℝ} {h : ℝ → ℝ} {M : ℝ}
    (hc : c ∈ Set.Icc a b) (hz : ∀ x ∈ Set.Icc a b \ {c}, h x = 0)
    (hM : ∀ x ∈ Set.Icc a b, |h x| ≤ M) (hhc : h c ≠ 0)
    (hca : c = a) (hlt : a < b) :
    ∀ ε > 0, ∃ P : IntervalPartition a b,
      upperDarbouxSum h P - lowerDarbouxSum h P < ε := by
  first
  | exact _root_.upper_lower_gap_left_endpoint
  | solve | apply _root_.upper_lower_gap_left_endpoint <;> assumption

#print axioms recovered_1

lemma recovered_2 {a b c : ℝ} {h : ℝ → ℝ} {M : ℝ}
    (hc : c ∈ Set.Icc a b) (hz : ∀ x ∈ Set.Icc a b \ {c}, h x = 0)
    (hM : ∀ x ∈ Set.Icc a b, |h x| ≤ M) (hhc : h c ≠ 0)
    (hcb : c = b) (hlt : a < b) :
    ∀ ε > 0, ∃ P : IntervalPartition a b,
      upperDarbouxSum h P - lowerDarbouxSum h P < ε := by
  first
  | exact _root_.upper_lower_gap_right_endpoint
  | solve | apply _root_.upper_lower_gap_right_endpoint <;> assumption

#print axioms recovered_2

lemma recovered_3 {a b : ℝ} {h : ℝ → ℝ}
    (P : IntervalPartition a b) (i : Fin P.n)
    (hzero : ∀ x ∈ Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ), h x = 0) :
    upperTag h P i = 0 ∧ lowerTag h P i = 0 := by
  first
  | exact _root_.upper_lower_gap_tag_zero_of_eq_zero
  | solve | apply _root_.upper_lower_gap_tag_zero_of_eq_zero <;> assumption

#print axioms recovered_3

lemma recovered_4 {a b c M ε : ℝ}
    (hMpos : 0 < M) (hca' : a < c) (hcb' : c < b) (hε : 0 < ε) :
    ∃ δ > 0,
      δ ≤ ε / (8 * M) ∧
      a < c - δ ∧ c - δ < c ∧ c < c + δ ∧ c + δ < b := by
  first
  | exact _root_.upper_lower_gap_middle_delta
  | solve | apply _root_.upper_lower_gap_middle_delta <;> assumption

#print axioms recovered_4

lemma recovered_5 {a b c δ : ℝ} {h : ℝ → ℝ}
    (hz : ∀ x ∈ Set.Icc a b \ {c}, h x = 0)
    (hright_lt : c - δ < c) (hcb' : c < b) :
    ∀ x ∈ Set.Icc a (c - δ), h x = 0 := by
  first
  | exact _root_.upper_lower_gap_middle_zero_left
  | solve | apply _root_.upper_lower_gap_middle_zero_left <;> assumption

#print axioms recovered_5

lemma recovered_6 {a b c δ : ℝ} {h : ℝ → ℝ}
    (hz : ∀ x ∈ Set.Icc a b \ {c}, h x = 0)
    (hca' : a < c) (hmid_lt : c < c + δ) :
    ∀ x ∈ Set.Icc (c + δ) b, h x = 0 := by
  first
  | exact _root_.upper_lower_gap_middle_zero_right
  | solve | apply _root_.upper_lower_gap_middle_zero_right <;> assumption

#print axioms recovered_6

lemma recovered_7 {a b c : ℝ} {h : ℝ → ℝ} {M δ : ℝ}
    (P1 : IntervalPartition a c) (P2 : IntervalPartition c b)
    (hgap1 : upperDarbouxSum h P1 - lowerDarbouxSum h P1 ≤ 2 * M * δ)
    (hgap2 : upperDarbouxSum h P2 - lowerDarbouxSum h P2 ≤ 2 * M * δ) :
    ∃ P : IntervalPartition a b,
      upperDarbouxSum h P - lowerDarbouxSum h P ≤ 4 * M * δ := by
  first
  | exact _root_.upper_lower_gap_append_gap
  | solve | apply _root_.upper_lower_gap_append_gap <;> assumption

#print axioms recovered_7

lemma recovered_8 {a b c : ℝ} {h : ℝ → ℝ} {M : ℝ}
    (hz : ∀ x ∈ Set.Icc a b \ {c}, h x = 0) (hM : ∀ x ∈ Set.Icc a b, |h x| ≤ M)
    (hhc : h c ≠ 0) (hca' : a < c) (hcb' : c < b) :
    ∀ ε > 0, ∃ P : IntervalPartition a b,
      upperDarbouxSum h P - lowerDarbouxSum h P < ε := by
  first
  | exact _root_.upper_lower_gap_middle
  | solve | apply _root_.upper_lower_gap_middle <;> assumption

#print axioms recovered_8

lemma recovered_9 {a b : ℝ} {h : ℝ → ℝ} {c : ℝ} {M : ℝ}
    (hc : c ∈ Set.Icc a b) (hz : ∀ x ∈ Set.Icc a b \ {c}, h x = 0)
    (hM : ∀ x ∈ Set.Icc a b, |h x| ≤ M) (hhc : h c ≠ 0) :
    ∀ ε > 0, ∃ P : IntervalPartition a b,
      upperDarbouxSum h P - lowerDarbouxSum h P < ε := by
  first
  | exact _root_.upper_lower_gap_of_eq_zero_off_singleton
  | solve | apply _root_.upper_lower_gap_of_eq_zero_off_singleton <;> assumption

#print axioms recovered_9

lemma recovered_10 {a b : ℝ} {h : ℝ → ℝ} {c : ℝ} {M : ℝ}
    (hM : ∀ x ∈ Set.Icc a b, |h x| ≤ M)
    (hz : ∀ x ∈ Set.Icc a b \ {c}, h x = 0) :
    ∀ P : IntervalPartition a b, lowerDarbouxSum h P ≤ 0 ∧ 0 ≤ upperDarbouxSum h P := by
  first
  | exact _root_.lower_upper_sum_sign_of_eq_zero_off_singleton
  | solve | apply _root_.lower_upper_sum_sign_of_eq_zero_off_singleton <;> assumption

#print axioms recovered_10

lemma recovered_11 {a b : ℝ} {h : ℝ → ℝ} {c : ℝ}
    (hc : c ∈ Set.Icc a b) (hz : ∀ x ∈ Set.Icc a b \ {c}, h x = 0) :
    ∃ hh : RiemannIntegrableOn h a b, riemannIntegral h a b hh = 0 := by
  first
  | exact _root_.riemannIntegral_eq_zero_of_eq_zero_off_singleton
  | solve | apply _root_.riemannIntegral_eq_zero_of_eq_zero_off_singleton <;> assumption

#print axioms recovered_11

lemma recovered_12 {a b : ℝ} {f g : ℝ → ℝ} {c : ℝ}
    (hc : c ∈ Set.Icc a b) (hf : RiemannIntegrableOn f a b)
    (hfg : ∀ x ∈ Set.Icc a b \ {c}, g x = f x) :
    ∃ hg : RiemannIntegrableOn g a b,
      riemannIntegral g a b hg = riemannIntegral f a b hf := by
  first
  | exact _root_.riemannIntegral_eq_of_eq_off_singleton
  | solve | apply _root_.riemannIntegral_eq_of_eq_off_singleton <;> assumption

#print axioms recovered_12

theorem recovered_13 {a b : ℝ} {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : RiemannIntegrableOn f a b) (hfin : S.Finite)
    (hfg : ∀ x ∈ Set.Icc a b \ S, g x = f x) :
    ∃ hg : RiemannIntegrableOn g a b,
      riemannIntegral g a b hg = riemannIntegral f a b hf := by
  first
  | exact _root_.riemannIntegral_eq_of_eq_off_finite
  | solve | apply _root_.riemannIntegral_eq_of_eq_off_finite <;> assumption

#print axioms recovered_13

lemma recovered_14 {a b : ℝ} {f : ℝ → ℝ}
    (hmono : MonotoneOn f (Set.Icc a b)) :
    RiemannIntegrableOn f a b := by
  first
  | exact _root_.monotoneOn_riemannIntegrableOn
  | solve | apply _root_.monotoneOn_riemannIntegrableOn <;> assumption

#print axioms recovered_14
end Section02
end Chap05



end Recovery_F_7e6828b252783896507f1c4a

import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap05.section02_part4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0f3ce322a3921d1001f1898b







open Filter Topology
open scoped Matrix
open scoped BigOperators
open scoped Pointwise

section Chap05
section Section02
/-  Lemma 5.2.7: A continuous function on a closed bounded interval `[a, b]`
belongs to `ℛ([a, b])`, i.e., it is Riemann integrable on that interval. -/

lemma recovered_0 {a b : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc a b)) :
    RiemannIntegrableOn f a b := by
  first
  | exact _root_.continuousOn_riemannIntegrableOn
  | solve | apply _root_.continuousOn_riemannIntegrableOn <;> assumption

#print axioms recovered_0

lemma recovered_1
    {a b : ℝ} {f : ℝ → ℝ} (hbound : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    {a_seq b_seq : ℕ → ℝ}
    (h_between : ∀ n, a < a_seq n ∧ a_seq n < b_seq n ∧ b_seq n < b)
    (ha : Tendsto a_seq atTop (𝓝 a)) (hb : Tendsto b_seq atTop (𝓝 b))
    (hf_seq : ∀ n, RiemannIntegrableOn f (a_seq n) (b_seq n)) :
    ∃ hf_ab : RiemannIntegrableOn f a b,
      Tendsto (fun n => riemannIntegral f (a_seq n) (b_seq n) (hf_seq n))
        atTop (𝓝 (riemannIntegral f a b hf_ab)) := by
  first
  | exact _root_.riemannIntegral_tendsto_of_nested_intervals
  | solve | apply _root_.riemannIntegral_tendsto_of_nested_intervals <;> assumption

#print axioms recovered_1

lemma recovered_2 {a b : ℝ} {f : ℝ → ℝ}
    (hcont : ∀ x ∈ Set.Icc a b, ContinuousAt f x) :
    ContinuousOn f (Set.Icc a b) := by
  first
  | exact _root_.continuousOn_Icc_of_continuousAt
  | solve | apply _root_.continuousOn_Icc_of_continuousAt <;> assumption

#print axioms recovered_2

lemma recovered_3 {a b : ℝ} {f : ℝ → ℝ}
    (hbound : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (hcont : ∀ x ∈ Set.Ioo a b, ContinuousAt f x) :
    RiemannIntegrableOn f a b := by
  first
  | exact _root_.riemannIntegrableOn_of_continuousAt_Ioo
  | solve | apply _root_.riemannIntegrableOn_of_continuousAt_Ioo <;> assumption

#print axioms recovered_3

theorem recovered_4 {a b : ℝ} {f : ℝ → ℝ}
    (hbound : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (hfinite : ({x | x ∈ Set.Icc a b ∧ ¬ ContinuousAt f x}).Finite) :
    RiemannIntegrableOn f a b := by
  first
  | exact _root_.riemannIntegrableOn_of_finite_discontinuities
  | solve | apply _root_.riemannIntegrableOn_of_finite_discontinuities <;> assumption

#print axioms recovered_4

lemma recovered_5 {a b : ℝ} {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ Set.Icc a b, g x = f x)
    (hf : RiemannIntegrableOn f a b) :
    ∃ hg : RiemannIntegrableOn g a b,
      riemannIntegral g a b hg = riemannIntegral f a b hf := by
  first
  | exact _root_.riemannIntegral_congr_on_Icc
  | solve | apply _root_.riemannIntegral_congr_on_Icc <;> assumption

#print axioms recovered_5
end Section02
end Chap05



end Recovery_F_0f3ce322a3921d1001f1898b

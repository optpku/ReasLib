import Lean
import Mathlib
import Analysis2_Tao_2022.Chap06.section06_part3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_12226411db64319c3ed1a9b9



section Chap06
section Section06

/-  Helper for Proposition 6.13(2): continuity of `derivWithin` and the pointwise bound
`|derivWithin| < 1` on `Icc a b` imply a uniform constant `c0 < 1` with
`‖derivWithin f (Icc a b) x‖ ≤ c0` on `Icc a b`. -/

lemma recovered_0
    {a b : ℝ} (f : ℝ → ℝ)
    (hcontDeriv : ContinuousOn (derivWithin f (Set.Icc a b)) (Set.Icc a b))
    (hderiv_lt_one : ∀ x ∈ Set.Icc a b, |derivWithin f (Set.Icc a b) x| < (1 : ℝ)) :
    ∃ c0 : ℝ, c0 < 1 ∧
      ∀ x ∈ Set.Icc a b, ‖derivWithin f (Set.Icc a b) x‖ ≤ c0 := by
  first
  | exact _root_.helperForProposition_6_13_2_uniformDerivWithinNormUpperBound
  | solve | apply _root_.helperForProposition_6_13_2_uniformDerivWithinNormUpperBound <;> assumption

#print axioms recovered_0

lemma recovered_1
    {a b : ℝ} (f : ℝ → ℝ) {c0 : ℝ}
    (hc0_lt_one : c0 < 1)
    (hbound : ∀ x ∈ Set.Icc a b, ‖derivWithin f (Set.Icc a b) x‖ ≤ c0) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ x ∈ Set.Icc a b, ‖derivWithin f (Set.Icc a b) x‖ ≤ c := by
  first
  | exact _root_.helperForProposition_6_13_2_positiveContractionConstant
  | solve | apply _root_.helperForProposition_6_13_2_positiveContractionConstant <;> assumption

#print axioms recovered_1

lemma recovered_2
    {a b : ℝ} (f : ℝ → ℝ)
    (hdiff : DifferentiableOn ℝ f (Set.Icc a b))
    {c : ℝ}
    (hderiv_le : ∀ z ∈ Set.Icc a b, ‖derivWithin f (Set.Icc a b) z‖ ≤ c) :
    ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ c * |x - y| := by
  first
  | exact _root_.helperForProposition_6_13_2_absDifferenceBoundFromDerivWithinBound
  | solve | apply _root_.helperForProposition_6_13_2_absDifferenceBoundFromDerivWithinBound <;> assumption

#print axioms recovered_2

theorem recovered_3
    {a b : ℝ} (f : ℝ → ℝ)
    (_hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Icc a b))
    (hcontDeriv : ContinuousOn (derivWithin f (Set.Icc a b)) (Set.Icc a b))
    (hderiv_lt_one : ∀ x ∈ Set.Icc a b, |derivWithin f (Set.Icc a b) x| < (1 : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ c * |x - y| := by
  first
  | exact _root_.deriv_strict_bound_on_interval_implies_strict_contraction
  | solve | apply _root_.deriv_strict_bound_on_interval_implies_strict_contraction <;> assumption

#print axioms recovered_3
end Section06
end Chap06



end Recovery_F_12226411db64319c3ed1a9b9

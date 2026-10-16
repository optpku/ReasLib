import Lean
import Mathlib
import Analysis2_Tao_2022.Chap04.section07_part3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e82ed33efa98b518df72ccfc




section Chap04
section Section07

/-  Helper for Proposition 4.7.14: floor-bracketing `x₀` between consecutive
`32^{-m}`-mesh points. -/

lemma recovered_0
    (x₀ : ℝ) (m : ℕ) :
    let j : ℤ := Int.floor (x₀ * (32 : ℝ) ^ m)
    let a : ℝ := (j : ℝ) / ((32 : ℝ) ^ m)
    let b : ℝ := ((j + 1 : ℤ) : ℝ) / ((32 : ℝ) ^ m)
    a ≤ x₀ ∧ x₀ < b ∧ b - a = 1 / ((32 : ℝ) ^ m) := by
  first
  | exact _root_.helperForProposition_4_7_14_gridBracket_by_floor
  | solve | apply _root_.helperForProposition_4_7_14_gridBracket_by_floor <;> assumption

#print axioms recovered_0

lemma recovered_1
    (m : ℕ) :
    ((8 : ℝ) ^ m) / ((32 : ℝ) ^ m) = 1 / ((4 : ℝ) ^ m) := by
  first
  | exact _root_.helperForProposition_4_7_14_powRatio_eight_div_thirtyTwo
  | solve | apply _root_.helperForProposition_4_7_14_powRatio_eight_div_thirtyTwo <;> assumption

#print axioms recovered_1

lemma recovered_2
    (x₀ y : ℝ) (m : ℕ)
    (hnum : 1 / (2 * (4 : ℝ) ^ m) ≤
      |scaledCosineSeriesFunction y - scaledCosineSeriesFunction x₀|)
    (hdist_pos : 0 < |y - x₀|)
    (hdist_le : |y - x₀| ≤ 1 / ((32 : ℝ) ^ m)) :
    (8 : ℝ) ^ m / 2 ≤
      |(scaledCosineSeriesFunction y - scaledCosineSeriesFunction x₀) / (y - x₀)| := by
  first
  | exact _root_.helperForProposition_4_7_14_secantLower_from_numerator_and_distance
  | solve | apply _root_.helperForProposition_4_7_14_secantLower_from_numerator_and_distance <;> assumption

#print axioms recovered_2

lemma recovered_3
    (x₀ : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ∃ y : ℝ,
      0 < |y - x₀| ∧
      |y - x₀| ≤ 1 / ((32 : ℝ) ^ m) ∧
      (8 : ℝ) ^ m / 2 ≤
        |((scaledCosineSeriesFunction y - scaledCosineSeriesFunction x₀) / (y - x₀))| := by
  first
  | exact _root_.helperForProposition_4_7_14_exists_large_local_secant
  | solve | apply _root_.helperForProposition_4_7_14_exists_large_local_secant <;> assumption

#print axioms recovered_3

lemma recovered_4
    (x₀ : ℝ) (hf : DifferentiableAt ℝ scaledCosineSeriesFunction x₀) :
    ∀ᶠ y in nhdsWithin x₀ (({x₀} : Set ℝ)ᶜ),
      |((scaledCosineSeriesFunction y - scaledCosineSeriesFunction x₀) / (y - x₀))| ≤
        |deriv scaledCosineSeriesFunction x₀| + 1 := by
  first
  | exact _root_.helperForProposition_4_7_14_eventual_secant_bound_of_differentiableAt
  | solve | apply _root_.helperForProposition_4_7_14_eventual_secant_bound_of_differentiableAt <;> assumption

#print axioms recovered_4

lemma recovered_5
    (δ : ℝ) (hδ : 0 < δ) (C : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧ 1 / ((32 : ℝ) ^ m) < δ ∧ C < (8 : ℝ) ^ m / 2 := by
  first
  | exact _root_.helperForProposition_4_7_14_choose_m_against_delta_and_C
  | solve | apply _root_.helperForProposition_4_7_14_choose_m_against_delta_and_C <;> assumption

#print axioms recovered_5

theorem recovered_6
    (x₀ : ℝ) :
    ¬ DifferentiableAt ℝ scaledCosineSeriesFunction x₀ := by
  first
  | exact _root_.scaledCosineSeries_nowhere_differentiable
  | solve | apply _root_.scaledCosineSeries_nowhere_differentiable <;> assumption

#print axioms recovered_6
end Section07
end Chap04



end Recovery_F_e82ed33efa98b518df72ccfc

import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_5
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a9177493e6942c41508e604a




-- Declarations for this item will be appended below by the statement pipeline.

section

open WithLp (toLp)

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-  The parabolic region `C = {(x₁, x₂) | x₁ + x₂^2 / 2 ≤ 0}` from Proposition 2.5. -/

def recovered_0 : Set E2 := {x : E2 | x 0 + x 1 ^ 2 / 2 ≤ 0}


example : @recovered_0 = @_root_.parabolicRegion := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (x : E2) :
    x ∈ parabolicRegion ↔ x 0 + x 1 ^ 2 / 2 ≤ 0 := by
  first
  | exact _root_.mem_parabolicRegion
  | exact _root_.mem_parabolicRegion (x := x)
  | solve | apply _root_.mem_parabolicRegion <;> assumption

#print axioms recovered_1

lemma recovered_2 (y x : E2) :
    inner ℝ y x = y 0 * x 0 + y 1 * x 1 := by
  first
  | exact _root_.parabolicRegion_pairing_eq
  | exact _root_.parabolicRegion_pairing_eq (y := y) (x := x)
  | solve | apply _root_.parabolicRegion_pairing_eq <;> assumption

#print axioms recovered_2

lemma recovered_3 {y : E2} (hy : 0 < y 0) :
    IsGreatest ((fun x : E2 ↦ (inner ℝ y x : EReal)) '' parabolicRegion)
      ((((y 1) ^ 2) / (2 * y 0) : ℝ) : EReal) := by
  first
  | exact _root_.parabolicRegionPositiveImageIsGreatest
  | exact _root_.parabolicRegionPositiveImageIsGreatest (y := y) (hy := hy)
  | solve | apply _root_.parabolicRegionPositiveImageIsGreatest <;> assumption

#print axioms recovered_3

lemma recovered_4 {y : E2} (hy : y 0 < 0) (r : ℝ) :
    ∃ x ∈ parabolicRegion, (r : EReal) < (inner ℝ y x : EReal) := by
  first
  | exact _root_.parabolicRegionWitnessAbove_of_fstNeg
  | exact _root_.parabolicRegionWitnessAbove_of_fstNeg (y := y) (hy := hy) (r := r)
  | solve | apply _root_.parabolicRegionWitnessAbove_of_fstNeg <;> assumption

#print axioms recovered_4

lemma recovered_5 {y : E2}
    (hy0 : y 0 = 0) (hy1 : y 1 ≠ 0) (r : ℝ) :
    ∃ x ∈ parabolicRegion, (r : EReal) < (inner ℝ y x : EReal) := by
  first
  | exact _root_.parabolicRegionWitnessAbove_of_fstZero_of_sndNeZero
  | exact _root_.parabolicRegionWitnessAbove_of_fstZero_of_sndNeZero (y := y) (hy0 := hy0) (hy1 := hy1) (r := r)
  | solve | apply _root_.parabolicRegionWitnessAbove_of_fstZero_of_sndNeZero <;> assumption

#print axioms recovered_5

theorem recovered_6 (y : E2) :
    σ[parabolicRegion] y =
      if 0 < y 0 then ((((y 1) ^ 2) / (2 * y 0) : ℝ) : EReal)
      else if y = 0 then (0 : EReal)
      else ⊤ := by
  first
  | exact _root_.support_function_parabolic_region
  | exact _root_.support_function_parabolic_region (y := y)
  | solve | apply _root_.support_function_parabolic_region <;> assumption

#print axioms recovered_6

theorem recovered_7 {y : E2} (hy : 0 < y 0) :
    σ[parabolicRegion] y = ((((y 1) ^ 2) / (2 * y 0) : ℝ) : EReal) := by
  first
  | exact _root_.support_function_parabolicRegion_of_pos
  | exact _root_.support_function_parabolicRegion_of_pos (y := y) (hy := hy)
  | solve | apply _root_.support_function_parabolicRegion_of_pos <;> assumption

#print axioms recovered_7

@[simp] theorem recovered_8 :
    σ[parabolicRegion] (0 : E2) = 0 := by
  first
  | exact _root_.support_function_parabolicRegion_zero
  | solve | apply _root_.support_function_parabolicRegion_zero <;> assumption

#print axioms recovered_8

theorem recovered_9 {y : E2} (hy : y 0 < 0) :
    σ[parabolicRegion] y = ⊤ := by
  first
  | exact _root_.support_function_parabolicRegion_of_fst_neg
  | exact _root_.support_function_parabolicRegion_of_fst_neg (y := y) (hy := hy)
  | solve | apply _root_.support_function_parabolicRegion_of_fst_neg <;> assumption

#print axioms recovered_9

theorem recovered_10 {y : E2}
    (hy0 : y 0 = 0) (hy1 : y 1 ≠ 0) :
    σ[parabolicRegion] y = ⊤ := by
  first
  | exact _root_.support_function_parabolicRegion_of_fst_zero_of_snd_ne_zero
  | exact _root_.support_function_parabolicRegion_of_fst_zero_of_snd_ne_zero (y := y) (hy0 := hy0) (hy1 := hy1)
  | solve | apply _root_.support_function_parabolicRegion_of_fst_zero_of_snd_ne_zero <;> assumption

#print axioms recovered_10
end



end Recovery_F_a9177493e6942c41508e604a

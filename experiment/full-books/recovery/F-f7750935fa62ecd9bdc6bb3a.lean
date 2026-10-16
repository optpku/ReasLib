import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap05.section02_part1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f7750935fa62ecd9bdc6bb3a






open Filter Topology
open scoped Matrix
open scoped BigOperators
open scoped Pointwise

section Chap05
section Section02

/-  A three-point partition of `[a, c]` with an interior point `b`. -/

lemma recovered_0 {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∃ P : IntervalPartition a c, b ∈ Set.range P.points := by
  first
  | exact _root_.intervalPartition_three_points
  | solve | apply _root_.intervalPartition_three_points <;> assumption

#print axioms recovered_0

lemma recovered_1 {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (P : IntervalPartition a c) :
    ∃ Q : IntervalPartition a c,
      IntervalPartition.IsRefinement P Q ∧ b ∈ Set.range Q.points := by
  first
  | exact _root_.intervalPartition_refine_with_point
  | solve | apply _root_.intervalPartition_refine_with_point <;> assumption

#print axioms recovered_1

lemma recovered_2 {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∃ P : IntervalPartition a b, ∀ i : Fin P.n, P.delta i < δ := by
  first
  | exact _root_.intervalPartition_small_delta
  | solve | apply _root_.intervalPartition_small_delta <;> assumption

#print axioms recovered_2

lemma recovered_3 {a b c : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hbc : b < c)
    (hbound : ∃ M : ℝ, ∀ x ∈ Set.Icc a c, |f x| ≤ M) :
    lowerDarbouxIntegral f a c =
        sSup (Set.range (fun P :
          {P : IntervalPartition a c // b ∈ Set.range P.points} =>
            lowerDarbouxSum f P.1)) ∧
      upperDarbouxIntegral f a c =
        sInf (Set.range (fun P :
          {P : IntervalPartition a c // b ∈ Set.range P.points} =>
            upperDarbouxSum f P.1)) := by
  first
  | exact _root_.darbouxIntegral_restrict_to_partitions_with_point
  | solve | apply _root_.darbouxIntegral_restrict_to_partitions_with_point <;> assumption

#print axioms recovered_3

lemma recovered_4 {a b c : ℝ} {f : ℝ → ℝ}
    (P : IntervalPartition a c) (hb : b ∈ Set.range P.points) :
    ∃ P1 : IntervalPartition a b, ∃ P2 : IntervalPartition b c,
      lowerDarbouxSum f P = lowerDarbouxSum f P1 + lowerDarbouxSum f P2 ∧
      upperDarbouxSum f P = upperDarbouxSum f P1 + upperDarbouxSum f P2 := by
  first
  | exact _root_.intervalPartition_split_at_point
  | solve | apply _root_.intervalPartition_split_at_point <;> assumption

#print axioms recovered_4

lemma recovered_5 {a b c : ℝ} {f : ℝ → ℝ}
    (P1 : IntervalPartition a b) (P2 : IntervalPartition b c) :
    ∃ P : IntervalPartition a c, b ∈ Set.range P.points ∧
      lowerDarbouxSum f P = lowerDarbouxSum f P1 + lowerDarbouxSum f P2 ∧
      upperDarbouxSum f P = upperDarbouxSum f P1 + upperDarbouxSum f P2 := by
  first
  | exact _root_.intervalPartition_append
  | solve | apply _root_.intervalPartition_append <;> assumption

#print axioms recovered_5
end Section02
end Chap05



end Recovery_F_f7750935fa62ecd9bdc6bb3a

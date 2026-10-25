import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_8
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
import ReasLib.Analysis.Convex.NegativeLog
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b820f1b7932152749c74c5f6



                                                                               

noncomputable section

                                                                                       
                                                                                               
                                                                                                
                                
recall conjugate_function_primal
recall conjugate_function_primal_apply

                                                                                              
             

def recovered_0 : ℝ → EReal :=
  fun x ↦ if 0 < x then ((-Real.log x : ℝ) : EReal) else ⊤

                                                                   

example : @recovered_0 = (by first | exact @_root_.negative_log_barrier | (apply _root_.negative_log_barrier <;> assumption) | (intros; apply _root_.negative_log_barrier <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 {x : ℝ} (hx : 0 < x) :
    negative_log_barrier x = ((-Real.log x : ℝ) : EReal) := by
  first
  | exact _root_.negative_log_barrier_of_pos
  | exact _root_.negative_log_barrier_of_pos (x := x) (hx := hx)
  | solve | apply _root_.negative_log_barrier_of_pos <;> assumption
  | solve | symm; apply _root_.negative_log_barrier_of_pos <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2 {x : ℝ} (hx : x ≤ 0) :
    negative_log_barrier x = ⊤ := by
  first
  | exact _root_.negative_log_barrier_of_nonpos
  | exact _root_.negative_log_barrier_of_nonpos (x := x) (hx := hx)
  | solve | apply _root_.negative_log_barrier_of_nonpos <;> assumption
  | solve | symm; apply _root_.negative_log_barrier_of_nonpos <;> assumption

#print axioms recovered_2

lemma recovered_3
    (y : ℝ) :
    Set.range
        (fun x : ℝ ↦ (((InnerProductSpace.toDualMap ℝ ℝ y) x : ℝ) : EReal) -
          negative_log_barrier x) =
      insert ⊥ ((fun x : ℝ ↦ ((x * y + Real.log x : ℝ) : EReal)) '' Set.Ioi (0 : ℝ)) := by
  first
  | exact _root_.negativeLogBarrierPairingRange_eq_insertBotImage
  | exact _root_.negativeLogBarrierPairingRange_eq_insertBotImage (y := y)
  | solve | apply _root_.negativeLogBarrierPairingRange_eq_insertBotImage <;> assumption
  | solve | symm; apply _root_.negativeLogBarrierPairingRange_eq_insertBotImage <;> assumption

#print axioms recovered_3

theorem recovered_4 (y : ℝ) :
    (negative_log_barrier∗) y =
      sSup ((fun x : ℝ ↦ ((x * y + Real.log x : ℝ) : EReal)) '' Set.Ioi (0 : ℝ)) := by
  first
  | exact _root_.negative_log_barrier_conjugate_eq_sSup_Ioi
  | exact _root_.negative_log_barrier_conjugate_eq_sSup_Ioi (y := y)
  | solve | apply _root_.negative_log_barrier_conjugate_eq_sSup_Ioi <;> assumption
  | solve | symm; apply _root_.negative_log_barrier_conjugate_eq_sSup_Ioi <;> assumption

#print axioms recovered_4

lemma recovered_5
    (y : ℝ) (hy : y < 0) :
    let x0 := -1 / y
    x0 ∈ Set.Ioi (0 : ℝ) ∧ x0 * y + Real.log x0 = -1 - Real.log (-y) := by
  first
  | exact _root_.negativeLogBarrierObjectiveAtCriticalPoint
  | exact _root_.negativeLogBarrierObjectiveAtCriticalPoint (y := y) (hy := hy)
  | solve | apply _root_.negativeLogBarrierObjectiveAtCriticalPoint <;> assumption
  | solve | symm; apply _root_.negativeLogBarrierObjectiveAtCriticalPoint <;> assumption

#print axioms recovered_5

lemma recovered_6
    (y x : ℝ) (hy : y < 0) (hx : x ∈ Set.Ioi (0 : ℝ)) :
    x * y + Real.log x ≤ -1 - Real.log (-y) := by
  first
  | exact _root_.negativeLogBarrierObjective_le_conjugateValue_of_neg
  | exact _root_.negativeLogBarrierObjective_le_conjugateValue_of_neg (y := y) (x := x) (hy := hy) (hx := hx)
  | solve | apply _root_.negativeLogBarrierObjective_le_conjugateValue_of_neg <;> assumption
  | solve | symm; apply _root_.negativeLogBarrierObjective_le_conjugateValue_of_neg <;> assumption

#print axioms recovered_6

lemma recovered_7
    (y : ℝ) (hy : y < 0) :
    IsGreatest
      ((fun x : ℝ ↦ ((x * y + Real.log x : ℝ) : EReal)) '' Set.Ioi (0 : ℝ))
      (((-1 - Real.log (-y) : ℝ) : EReal)) := by
  first
  | exact _root_.negativeLogBarrierObjectiveEReal_isGreatest_of_neg
  | exact _root_.negativeLogBarrierObjectiveEReal_isGreatest_of_neg (y := y) (hy := hy)
  | solve | apply _root_.negativeLogBarrierObjectiveEReal_isGreatest_of_neg <;> assumption
  | solve | symm; apply _root_.negativeLogBarrierObjectiveEReal_isGreatest_of_neg <;> assumption

#print axioms recovered_7

lemma recovered_8
    (y : ℝ) (hy0 : 0 ≤ y) :
    ∀ z : ℝ, ∃ x ∈ Set.Ioi (0 : ℝ), z < x * y + Real.log x := by
  first
  | exact _root_.negativeLogBarrierObjectiveAboveAnyReal_of_nonneg
  | exact _root_.negativeLogBarrierObjectiveAboveAnyReal_of_nonneg (y := y) (hy0 := hy0)
  | solve | apply _root_.negativeLogBarrierObjectiveAboveAnyReal_of_nonneg <;> assumption
  | solve | symm; apply _root_.negativeLogBarrierObjectiveAboveAnyReal_of_nonneg <;> assumption

#print axioms recovered_8

theorem recovered_9 (y : ℝ) :
    (negative_log_barrier∗) y =
      if y < 0 then ((-1 - Real.log (-y) : ℝ) : EReal) else ⊤ := by
  first
  | exact _root_.negative_log_barrier_conjugate_eq
  | exact _root_.negative_log_barrier_conjugate_eq (y := y)
  | solve | apply _root_.negative_log_barrier_conjugate_eq <;> assumption
  | solve | symm; apply _root_.negative_log_barrier_conjugate_eq <;> assumption

#print axioms recovered_9
end



end Recovery_F_b820f1b7932152749c74c5f6

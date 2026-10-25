import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_19
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_42
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Lemma_1_1
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
import ReasLib.Analysis.Convex.UnitBallBarrier
import ReasLib.Analysis.Normed.Dual
import ReasLib.Analysis.Real.Sqrt
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f2cef1e4a6e624357c540b85





                                                                               

noncomputable section

universe u

                                                                                                
                                                                                        
                                                                                                 
                                                                                             
               

section

variable {E : Type u} [NormedAddCommGroup E]

                                                                                             
              

def recovered_0 : E → EReal :=
  fun x ↦
    if ‖x‖ ≤ 1 then ((-Real.sqrt (1 - ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal) else ⊤

                                                                                               
                                                        
                                                                                                  
                           

example : @recovered_0 = (by first | exact @_root_.negative_sqrt_one_sub_norm_sq_extension | (apply _root_.negative_sqrt_one_sub_norm_sq_extension <;> assumption) | (intros; apply _root_.negative_sqrt_one_sub_norm_sq_extension <;> assumption)) := rfl
#print axioms recovered_0

theorem recovered_1 (x : E) :
    negative_sqrt_one_sub_norm_sq_extension x =
      if ‖x‖ ≤ 1 then ((-Real.sqrt (1 - ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal) else ⊤ := by
  first
  | exact _root_.negative_sqrt_one_sub_norm_sq_extension_apply
  | exact _root_.negative_sqrt_one_sub_norm_sq_extension_apply (x := x)
  | solve | apply _root_.negative_sqrt_one_sub_norm_sq_extension_apply <;> assumption
  | solve | symm; apply _root_.negative_sqrt_one_sub_norm_sq_extension_apply <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2
    {x : E} (hx : ‖x‖ ≤ 1) :
    negative_sqrt_one_sub_norm_sq_extension x =
      ((-Real.sqrt (1 - ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact _root_.negative_sqrt_one_sub_norm_sq_extension_of_norm_le_one
  | exact _root_.negative_sqrt_one_sub_norm_sq_extension_of_norm_le_one (x := x) (hx := hx)
  | solve | apply _root_.negative_sqrt_one_sub_norm_sq_extension_of_norm_le_one <;> assumption
  | solve | symm; apply _root_.negative_sqrt_one_sub_norm_sq_extension_of_norm_le_one <;> assumption

#print axioms recovered_2

@[simp] theorem recovered_3
    {x : E} (hx : 1 < ‖x‖) :
    negative_sqrt_one_sub_norm_sq_extension x = ⊤ := by
  first
  | exact _root_.negative_sqrt_one_sub_norm_sq_extension_of_one_lt_norm
  | exact _root_.negative_sqrt_one_sub_norm_sq_extension_of_one_lt_norm (x := x) (hx := hx)
  | solve | apply _root_.negative_sqrt_one_sub_norm_sq_extension_of_one_lt_norm <;> assumption
  | solve | symm; apply _root_.negative_sqrt_one_sub_norm_sq_extension_of_one_lt_norm <;> assumption

#print axioms recovered_3
end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

recall conjugate_function
recall conjugate_function_apply
recall dualNorm
recall exists_dualNorm_eq_apply

omit [FiniteDimensional ℝ E] in
                                                                                                  
                                                   

lemma recovered_4 (y : Module.Dual ℝ E) {x : E} (hx : ‖x‖ ≤ 1) :
    ((y x : EReal) - negative_sqrt_one_sub_norm_sq_extension x) =
      (((y x + Real.sqrt (1 - ‖x‖ ^ (2 : ℕ))) : ℝ) : EReal) := by
  first
  | exact _root_.conjugateObjective_onClosedUnitBall
  | exact _root_.conjugateObjective_onClosedUnitBall (y := y) (x := x) (hx := hx)
  | solve | apply _root_.conjugateObjective_onClosedUnitBall <;> assumption
  | solve | symm; apply _root_.conjugateObjective_onClosedUnitBall <;> assumption

#print axioms recovered_4

lemma recovered_5 (y : Module.Dual ℝ E) (hy : 0 < dualNorm y) :
    ∃ u : E, ‖u‖ = 1 ∧ y u = dualNorm y := by
  first
  | exact _root_.exists_unitDualNormWitnessOfPos
  | exact _root_.exists_unitDualNormWitnessOfPos (y := y) (hy := hy)
  | solve | apply _root_.exists_unitDualNormWitnessOfPos <;> assumption
  | solve | symm; apply _root_.exists_unitDualNormWitnessOfPos <;> assumption

#print axioms recovered_5

lemma recovered_6 (d α : ℝ) (hd : 0 ≤ d) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    α * d + Real.sqrt (1 - α ^ (2 : ℕ)) ≤ Real.sqrt (d ^ (2 : ℕ) + 1) := by
  first
  | exact _root_.scalarBarrierObjective_le
  | exact _root_.scalarBarrierObjective_le (d := d) (α := α) (hd := hd) (hα0 := hα0) (hα1 := hα1)
  | solve | apply _root_.scalarBarrierObjective_le <;> assumption
  | solve | symm; apply _root_.scalarBarrierObjective_le <;> assumption

#print axioms recovered_6

lemma recovered_7 (d : ℝ) :
    (d / Real.sqrt (d ^ (2 : ℕ) + 1)) * d +
        Real.sqrt (1 - (d / Real.sqrt (d ^ (2 : ℕ) + 1)) ^ (2 : ℕ)) =
      Real.sqrt (d ^ (2 : ℕ) + 1) := by
  first
  | exact _root_.scalarBarrierObjective_eq_optimizer
  | exact _root_.scalarBarrierObjective_eq_optimizer (d := d)
  | solve | apply _root_.scalarBarrierObjective_eq_optimizer <;> assumption
  | solve | symm; apply _root_.scalarBarrierObjective_eq_optimizer <;> assumption

#print axioms recovered_7

lemma recovered_8 (y : Module.Dual ℝ E) :
    ∃ x : E, ‖x‖ ≤ 1 ∧
      (((y x + Real.sqrt (1 - ‖x‖ ^ (2 : ℕ))) : ℝ) : EReal) =
        ((Real.sqrt (dualNorm y ^ (2 : ℕ) + 1) : ℝ) : EReal) := by
  first
  | exact _root_.unitBallBarrierAttainsTargetValue
  | exact _root_.unitBallBarrierAttainsTargetValue (y := y)
  | solve | apply _root_.unitBallBarrierAttainsTargetValue <;> assumption
  | solve | symm; apply _root_.unitBallBarrierAttainsTargetValue <;> assumption

#print axioms recovered_8

theorem recovered_9
    (y : Module.Dual ℝ E) :
    conjugate_function negative_sqrt_one_sub_norm_sq_extension y =
      ((Real.sqrt (dualNorm y ^ (2 : ℕ) + 1) : ℝ) : EReal) := by
  first
  | exact _root_.negative_sqrt_one_sub_norm_sq_extension_conjugate_eq
  | exact _root_.negative_sqrt_one_sub_norm_sq_extension_conjugate_eq (y := y)
  | solve | apply _root_.negative_sqrt_one_sub_norm_sq_extension_conjugate_eq <;> assumption
  | solve | symm; apply _root_.negative_sqrt_one_sub_norm_sq_extension_conjugate_eq <;> assumption

#print axioms recovered_9
end


end


end Recovery_F_f2cef1e4a6e624357c540b85

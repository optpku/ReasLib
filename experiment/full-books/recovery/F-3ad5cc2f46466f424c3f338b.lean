import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_2
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_9
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
import ReasLib.Analysis.Convex.Conjugate.Indicator
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_3ad5cc2f46466f424c3f338b





                                                                               

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

                                                                                     
                                                                                              
                                                                              
                                       
                                                                                                   
                                                                               

                                                                                                  
                                                                                           
                                     
                                                                                              
                                                  

theorem recovered_0 (C : Set E) :
    conjugate_function (δ_ C) = σ_ C := by
  first
  | exact _root_.conjugate_function_extendedIndicator_eq_support_function
  | exact _root_.conjugate_function_extendedIndicator_eq_support_function (C := C)
  | solve | apply _root_.conjugate_function_extendedIndicator_eq_support_function <;> assumption
  | solve | symm; apply _root_.conjugate_function_extendedIndicator_eq_support_function <;> assumption

#print axioms recovered_0

theorem recovered_1 (C : Set E)
    (y : Module.Dual ℝ E) :
    conjugate_function (δ_ C) y = (σ_ C) y := by
  first
  | exact _root_.conjugate_function_extendedIndicator_apply_eq_support_function
  | exact _root_.conjugate_function_extendedIndicator_apply_eq_support_function (C := C) (y := y)
  | solve | apply _root_.conjugate_function_extendedIndicator_apply_eq_support_function <;> assumption
  | solve | symm; apply _root_.conjugate_function_extendedIndicator_apply_eq_support_function <;> assumption

#print axioms recovered_1
end



end Recovery_F_3ad5cc2f46466f424c3f338b

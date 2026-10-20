import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_2
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
import ReasLib.Analysis.Convex.Conjugate
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2f69f88493fc53566449df03




                                                                               

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

                                                                                               
                                                              
                                                                                                 
                                                                 
recall IsProperExtendedRealFunction
recall conjugate_function
recall conjugate_function_apply

                                                                                                  
                                       
                                                                                                  
                                                                                                

theorem recovered_0 (f : E → EReal) (x : E) (y : Module.Dual ℝ E)
    (hproper : IsProperExtendedRealFunction f) :
    f x + conjugate_function f y ≥ (y x : EReal) := by
  first
  | exact _root_.fenchel_inequality
  | exact _root_.fenchel_inequality (f := f) (x := x) (y := y) (hproper := hproper)
  | solve | apply _root_.fenchel_inequality <;> assumption
  | solve | symm; apply _root_.fenchel_inequality <;> assumption

#print axioms recovered_0
end



end Recovery_F_2f69f88493fc53566449df03

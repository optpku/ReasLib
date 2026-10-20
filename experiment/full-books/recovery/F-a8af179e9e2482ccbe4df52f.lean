import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_2
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
import ReasLib.Analysis.Convex.Conjugate
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a8af179e9e2482ccbe4df52f



                                                                               

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

  
                                                                                            
                                                                                           
                                                                                              
                                                                                           
                                
  
                                                                                        
                                                                             
                                                                                                 
                                                                                              
                                                            

noncomputable def recovered_0 (f : E → EReal) : E → EReal :=
  fun x ↦ conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x)

                                                                                               
       

example : @recovered_0 = (by first | exact @_root_.biconjugate_function | (apply _root_.biconjugate_function <;> assumption) | (intros; apply _root_.biconjugate_function <;> assumption)) := rfl
#print axioms recovered_0

theorem recovered_1 (f : E → EReal) (x : E) :
    biconjugate_function f x =
      sSup (Set.range fun y : Module.Dual ℝ E ↦ (y x : EReal) - conjugate_function f y) := by
  first
  | exact _root_.biconjugate_function_apply
  | exact _root_.biconjugate_function_apply (f := f) (x := x)
  | solve | apply _root_.biconjugate_function_apply <;> assumption
  | solve | symm; apply _root_.biconjugate_function_apply <;> assumption

#print axioms recovered_1
end



end Recovery_F_a8af179e9e2482ccbe4df52f

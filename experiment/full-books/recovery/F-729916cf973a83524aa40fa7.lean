import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
import ReasLib.Analysis.Convex.Conjugate
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_729916cf973a83524aa40fa7



                                                                               

universe u

open InnerProductSpace (toDualMap)

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

                                                                                               
                                                                                              
                                                                                               
                                                                                                
       

                                                                                              
                                                                                         
                                                                                              
                                 

noncomputable def recovered_0 (f : E → EReal) : Module.Dual ℝ E → EReal :=
  fun y ↦ sSup (Set.range fun x : E ↦ (y x : EReal) - f x)

                                                                                             
                          

example : @recovered_0 = (by first | exact @_root_.conjugate_function | (apply _root_.conjugate_function <;> assumption) | (intros; apply _root_.conjugate_function <;> assumption)) := rfl
#print axioms recovered_0

theorem recovered_1 (f : E → EReal) (y : Module.Dual ℝ E) :
    conjugate_function f y = sSup (Set.range fun x : E ↦ (y x : EReal) - f x) := by
  first
  | exact _root_.conjugate_function_apply
  | exact _root_.conjugate_function_apply (f := f) (y := y)
  | solve | apply _root_.conjugate_function_apply <;> assumption
  | solve | symm; apply _root_.conjugate_function_apply <;> assumption

#print axioms recovered_1
end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

                                                                                              
                                                                     

noncomputable abbrev recovered_2 (f : E → EReal) : E → EReal :=
  fun x ↦ conjugate_function f (toDualMap ℝ E x)


example : @recovered_2 = (by first | exact @_root_.conjugate_function_primal | (apply _root_.conjugate_function_primal <;> assumption) | (intros; apply _root_.conjugate_function_primal <;> assumption)) := rfl
#print axioms recovered_2
end

                                                                        

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

                                                                                              
                        

theorem recovered_3 (f : E → EReal) (x : E) :
    (f∗) x = conjugate_function f (toDualMap ℝ E x) := by
  first
  | exact _root_.conjugate_function_primal_apply
  | exact _root_.conjugate_function_primal_apply (f := f) (x := x)
  | solve | apply _root_.conjugate_function_primal_apply <;> assumption
  | solve | symm; apply _root_.conjugate_function_primal_apply <;> assumption

#print axioms recovered_3
end



end Recovery_F_729916cf973a83524aa40fa7

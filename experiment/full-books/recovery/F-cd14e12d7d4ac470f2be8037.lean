import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_2
import ReasLib.Order.Minimizer
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_cd14e12d7d4ac470f2be8037



                                                                               

universe u v

section

variable {E : Type u} {α : Type v} [Preorder α]

                                                                                                 
                                                                                               
                                                                                                  
                                                                                                 
                                                                                                

                                                                                                  
                                                                   

def recovered_0 (f : E → α) : Set E :=
  {x | IsMinOn f Set.univ x}

                                                                                                  
                                                             
                                                                                             
                 

example : @recovered_0 = (by first | exact @_root_.unconstrained_problem_solutions | (apply _root_.unconstrained_problem_solutions <;> assumption) | (intros; apply _root_.unconstrained_problem_solutions <;> assumption)) := rfl
#print axioms recovered_0

theorem recovered_1 {f : E → α} {x : E} :
    x ∈ unconstrained_problem_solutions f ↔ IsMinOn f Set.univ x := by
  first
  | exact _root_.mem_unconstrained_problem_solutions_iff
  | exact _root_.mem_unconstrained_problem_solutions_iff (f := f) (x := x)
  | solve | apply _root_.mem_unconstrained_problem_solutions_iff <;> assumption
  | solve | symm; apply _root_.mem_unconstrained_problem_solutions_iff <;> assumption

#print axioms recovered_1

theorem recovered_2 {f : E → α} {x : E} :
    x ∈ unconstrained_problem_solutions f ↔ ∀ y, f x ≤ f y := by
  first
  | exact _root_.mem_unconstrained_problem_solutions_iff_forall_le
  | exact _root_.mem_unconstrained_problem_solutions_iff_forall_le (f := f) (x := x)
  | solve | apply _root_.mem_unconstrained_problem_solutions_iff_forall_le <;> assumption
  | solve | symm; apply _root_.mem_unconstrained_problem_solutions_iff_forall_le <;> assumption

#print axioms recovered_2
end



end Recovery_F_cd14e12d7d4ac470f2be8037

import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_5
import ReasLib.Order.Minimizer
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_37b1bdedb608e46d9b1d23ae



                                                                               

universe u v

section

variable {E : Type u} {α : Type v} [Preorder α]

                                                                                               
                                                                                             
                                                                                                  
                                                                                         
                            

                                                                                                 
                                                     

def recovered_0 (f : E → α) (C : Set E) : Set E :=
  {x | x ∈ C ∧ IsMinOn f C x}

                                                                                                 
                                                                        
                                                                                                  
                        

example : @recovered_0 = (by first | exact @_root_.constrained_problem_solutions | (apply _root_.constrained_problem_solutions <;> assumption) | (intros; apply _root_.constrained_problem_solutions <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 {f : E → α} {C : Set E} {x : E} :
    x ∈ constrained_problem_solutions f C ↔ x ∈ C ∧ IsMinOn f C x := by
  first
  | exact _root_.mem_constrained_problem_solutions_iff
  | exact _root_.mem_constrained_problem_solutions_iff (f := f) (C := C) (x := x)
  | solve | apply _root_.mem_constrained_problem_solutions_iff <;> assumption
  | solve | symm; apply _root_.mem_constrained_problem_solutions_iff <;> assumption

#print axioms recovered_1

theorem recovered_2 {f : E → α} {C : Set E} {x : E} :
    x ∈ constrained_problem_solutions f C ↔ x ∈ C ∧ ∀ y ∈ C, f x ≤ f y := by
  first
  | exact _root_.mem_constrained_problem_solutions_iff_mem_and_forall_le
  | exact _root_.mem_constrained_problem_solutions_iff_mem_and_forall_le (f := f) (C := C) (x := x)
  | solve | apply _root_.mem_constrained_problem_solutions_iff_mem_and_forall_le <;> assumption
  | solve | symm; apply _root_.mem_constrained_problem_solutions_iff_mem_and_forall_le <;> assumption

#print axioms recovered_2
end



end Recovery_F_37b1bdedb608e46d9b1d23ae

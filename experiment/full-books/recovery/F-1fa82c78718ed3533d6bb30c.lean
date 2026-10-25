import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_15
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_1
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_2
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_2
import ReasLib.Analysis.Convex.ConstrainedFunction
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1fa82c78718ed3533d6bb30c






                                                                               

open Set

universe u

noncomputable section

                                                                                                  
                                                                                  
                                                                                      
                                                                                                
                                                                                            
                                                                                               
                                                                                           
                                                   
recall extendedIndicator
recall realEpigraph
recall is_convex_function

section

variable {E : Type u}

                                                                                      
                                                                                           

def recovered_0 (f : E → EReal) (C : Set E) : E → EReal :=
  open scoped Classical in
  C.piecewise f fun _ ↦ (⊤ : EReal)

                                                                                       
                                                                                  
                                                                                                 

example : @recovered_0 = (by first | exact @_root_.constrained_problem_objective | (apply _root_.constrained_problem_objective <;> assumption) | (intros; apply _root_.constrained_problem_objective <;> assumption)) := rfl
#print axioms recovered_0

theorem recovered_1
    (f : E → EReal) (C : Set E) (h_ne_bot : ∀ x ∉ C, f x ≠ ⊥) :
    constrained_problem_objective f C = f + extendedIndicator C := by
  first
  | exact _root_.constrained_problem_objective_eq_add_extendedIndicator
  | exact _root_.constrained_problem_objective_eq_add_extendedIndicator (f := f) (C := C) (h_ne_bot := h_ne_bot)
  | solve | apply _root_.constrained_problem_objective_eq_add_extendedIndicator <;> assumption
  | solve | symm; apply _root_.constrained_problem_objective_eq_add_extendedIndicator <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2
    (f : E → EReal) {C : Set E} {x : E} (hx : x ∈ C) :
    constrained_problem_objective f C x = f x := by
  first
  | exact _root_.constrained_problem_objective_of_mem
  | exact _root_.constrained_problem_objective_of_mem (f := f) (C := C) (x := x) (hx := hx)
  | solve | apply _root_.constrained_problem_objective_of_mem <;> assumption
  | solve | symm; apply _root_.constrained_problem_objective_of_mem <;> assumption

#print axioms recovered_2

@[simp] theorem recovered_3
    (f : E → EReal) {C : Set E} {x : E} (hx : x ∉ C) :
    constrained_problem_objective f C x = ⊤ := by
  first
  | exact _root_.constrained_problem_objective_of_not_mem
  | exact _root_.constrained_problem_objective_of_not_mem (f := f) (C := C) (x := x) (hx := hx)
  | solve | apply _root_.constrained_problem_objective_of_not_mem <;> assumption
  | solve | symm; apply _root_.constrained_problem_objective_of_not_mem <;> assumption

#print axioms recovered_3

@[simp] theorem recovered_4
    (f : E → EReal) (C : Set E) (x : E) :
    x ∈ effective_domain (constrained_problem_objective f C) ↔
      x ∈ C ∧ x ∈ effective_domain f := by
  first
  | exact _root_.mem_effective_domain_constrained_problem_objective
  | exact _root_.mem_effective_domain_constrained_problem_objective (f := f) (C := C) (x := x)
  | solve | apply _root_.mem_effective_domain_constrained_problem_objective <;> assumption
  | solve | symm; apply _root_.mem_effective_domain_constrained_problem_objective <;> assumption

#print axioms recovered_4

theorem recovered_5
    (f : E → EReal) (C : Set E) :
    effective_domain (constrained_problem_objective f C) = C ∩ effective_domain f := by
  first
  | exact _root_.effective_domain_constrained_problem_objective
  | exact _root_.effective_domain_constrained_problem_objective (f := f) (C := C)
  | solve | apply _root_.effective_domain_constrained_problem_objective <;> assumption
  | solve | symm; apply _root_.effective_domain_constrained_problem_objective <;> assumption

#print axioms recovered_5

theorem recovered_6
    (f : E → EReal) (C : Set E) :
    realEpigraph (constrained_problem_objective f C) =
      (C ×ˢ (Set.univ : Set ℝ)) ∩ realEpigraph f := by
  first
  | exact _root_.realEpigraph_constrained_problem_objective
  | exact _root_.realEpigraph_constrained_problem_objective (f := f) (C := C)
  | solve | apply _root_.realEpigraph_constrained_problem_objective <;> assumption
  | solve | symm; apply _root_.realEpigraph_constrained_problem_objective <;> assumption

#print axioms recovered_6
end

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]

                                                                                                 
                                                                                                
                                                                                       
                                                                                          
                                 

theorem recovered_7
    {f : E → EReal} {C : Set E} (hf : is_convex_function f) (hC : Convex ℝ C) :
    is_convex_function (constrained_problem_objective f C) := by
  first
  | exact _root_.is_convex_function_constrained_problem_objective
  | exact _root_.is_convex_function_constrained_problem_objective (f := f) (C := C) (hf := hf) (hC := hC)
  | solve | apply _root_.is_convex_function_constrained_problem_objective <;> assumption
  | solve | symm; apply _root_.is_convex_function_constrained_problem_objective <;> assumption

#print axioms recovered_7
end


end


end Recovery_F_1fa82c78718ed3533d6bb30c

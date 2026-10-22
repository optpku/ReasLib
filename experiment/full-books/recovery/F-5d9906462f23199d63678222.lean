import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Definition_13_9
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_4_2
import ReasLib.Analysis.Convex.ConstrainedFunction
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_5d9906462f23199d63678222



                                                                               

universe u

section

variable {E : Type u}

                                                                                            
          

                                                         
                                                                         
                                                                                              
                      
                                                                                  
                                
                                                                        
                                                                                   

                                                                                             
                                                                                                 
                                                                                                
                                                                       

                                                                                                
                        
recall unconstrained_problem_solutions_constrained_problem_objective_eq

                                                                                                 
                                                                                 
recall unconstrained_problem_solutions_composite_indicator_eq

                                                                                          
                                                                        

theorem recovered_0
    {f : E → EReal} {C : Set E} {x : E} (hC_dom : (C ∩ effective_domain f).Nonempty) :
    IsMinOn (constrained_problem_objective f C) Set.univ x ↔ x ∈ C ∧ IsMinOn f C x := by
  first
  | exact _root_.isMinOn_constrained_problem_objective_iff
  | exact _root_.isMinOn_constrained_problem_objective_iff (f := f) (C := C) (x := x) (hC_dom := hC_dom)
  | solve | apply _root_.isMinOn_constrained_problem_objective_iff <;> assumption
  | solve | symm; apply _root_.isMinOn_constrained_problem_objective_iff <;> assumption

#print axioms recovered_0

theorem recovered_1
    {f : E → EReal} {C : Set E} {x : E} (hC_dom : (C ∩ effective_domain f).Nonempty)
    (h_ne_bot : ∀ y ∉ C, f y ≠ ⊥) :
    IsMinOn (composite_model_objective f (extendedIndicator C)) Set.univ x ↔
      x ∈ C ∧ IsMinOn f C x := by
  first
  | exact _root_.isMinOn_add_extendedIndicator_iff
  | exact _root_.isMinOn_add_extendedIndicator_iff (f := f) (C := C) (x := x) (hC_dom := hC_dom) (h_ne_bot := h_ne_bot)
  | solve | apply _root_.isMinOn_add_extendedIndicator_iff <;> assumption
  | solve | symm; apply _root_.isMinOn_add_extendedIndicator_iff <;> assumption

#print axioms recovered_1
end



end Recovery_F_5d9906462f23199d63678222

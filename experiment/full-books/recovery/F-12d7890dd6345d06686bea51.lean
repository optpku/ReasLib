import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_12d7890dd6345d06686bea51



                                                                               

universe u v

section

variable {E : Type u} {α : Type v} [Add α]

                                                                                               
                                                                                                 
                                                                                                 
                                                                                      

                                                                                            
                                                                     

abbrev recovered_0 (f g : E → α) : E → α := f + g

                                                                                                   
                                                                                             

example : @recovered_0 = (by first | exact @_root_.composite_model_objective | (apply _root_.composite_model_objective <;> assumption) | (intros; apply _root_.composite_model_objective <;> assumption)) := rfl
#print axioms recovered_0

theorem recovered_1 (f g : E → α) :
    composite_model_objective f g = f + g := by
  first
  | exact _root_.composite_model_objective_eq_add
  | exact _root_.composite_model_objective_eq_add (f := f) (g := g)
  | solve | apply _root_.composite_model_objective_eq_add <;> assumption
  | solve | symm; apply _root_.composite_model_objective_eq_add <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2 (f g : E → α) (x : E) :
    composite_model_objective f g x = f x + g x := by
  first
  | exact _root_.composite_model_objective_apply
  | exact _root_.composite_model_objective_apply (f := f) (g := g) (x := x)
  | solve | apply _root_.composite_model_objective_apply <;> assumption
  | solve | symm; apply _root_.composite_model_objective_apply <;> assumption

#print axioms recovered_2
end

section

variable {E : Type u} {α : Type v} [Add α] [Preorder α]

                                                                                              
           
                                                                                         
                                                                                          
                  

theorem recovered_3
    {f g : E → α} {s : Set E} {x : E} :
    IsMinOn (composite_model_objective f g) s x ↔
      IsMinOn (f + g) s x := by
  first
  | exact _root_.isMinOn_composite_model_objective_iff
  | exact _root_.isMinOn_composite_model_objective_iff (f := f) (g := g) (s := s) (x := x)
  | solve | apply _root_.isMinOn_composite_model_objective_iff <;> assumption
  | solve | symm; apply _root_.isMinOn_composite_model_objective_iff <;> assumption

#print axioms recovered_3
end



end Recovery_F_12d7890dd6345d06686bea51

import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_5
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_15395e781fb3ec21a9793c79




                                                                               

universe u v

noncomputable section

section

variable {E : Type u} {Y : Type v}
variable [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup Y] [Module ℝ Y]

                                  
                                                                                 
                                                                                       
                                                                                        
                              

                                                              
                                                          
                                                                    
                                                                      
                                                                                            
        

                                                                                           
                                                                                

                                                                                                 
                                                                    

def recovered_0
    (f : E → EReal) (A : E →ₗ[ℝ] Y) : Module.Dual ℝ Y → EReal :=
  conjugate_function f ∘ A.dualMap

                                                                                                   
                                                                         
                                                                                  

example : @recovered_0 = @_root_.dual_based_proximal_gradient_dual_F_term := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (f : E → EReal) (A : E →ₗ[ℝ] Y) (y : Module.Dual ℝ Y) :
    dual_based_proximal_gradient_dual_F_term f A y =
      conjugate_function f (A.dualMap y) := by
  first
  | exact _root_.dual_based_proximal_gradient_dual_F_term_apply
  | exact _root_.dual_based_proximal_gradient_dual_F_term_apply (f := f) (A := A) (y := y)
  | solve | apply _root_.dual_based_proximal_gradient_dual_F_term_apply <;> assumption

#print axioms recovered_1

def recovered_2
    (g : Y → EReal) : Module.Dual ℝ Y → EReal :=
  conjugate_function g ∘ Neg.neg

                                                                                                 
                                                           
                                                                                

example : @recovered_2 = @_root_.dual_based_proximal_gradient_dual_G_term := rfl
#print axioms recovered_2

@[simp] theorem recovered_3
    (g : Y → EReal) (y : Module.Dual ℝ Y) :
    dual_based_proximal_gradient_dual_G_term g y =
      conjugate_function g (-y) := by
  first
  | exact _root_.dual_based_proximal_gradient_dual_G_term_apply
  | exact _root_.dual_based_proximal_gradient_dual_G_term_apply (g := g) (y := y)
  | solve | apply _root_.dual_based_proximal_gradient_dual_G_term_apply <;> assumption

#print axioms recovered_3

theorem recovered_4
    (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y) (y : Module.Dual ℝ Y)
    (hF : dual_based_proximal_gradient_dual_F_term f A y ≠ ⊥)
    (hG : dual_based_proximal_gradient_dual_G_term g y ≠ ⊥) :
    composite_model_objective
        (dual_based_proximal_gradient_dual_F_term f A)
        (dual_based_proximal_gradient_dual_G_term g) y =
      -dual_based_proximal_gradient_lagrange_dual_objective f g A y := by
  first
  | exact _root_.DualBasedProximalGradient.sum_eq_neg_lagrange_dual_objective
  | exact _root_.DualBasedProximalGradient.sum_eq_neg_lagrange_dual_objective (f := f) (g := g) (A := A) (y := y) (hF := hF) (hG := hG)
  | solve | apply _root_.DualBasedProximalGradient.sum_eq_neg_lagrange_dual_objective <;> assumption

#print axioms recovered_4

theorem recovered_5
    (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y)
    (hF : ∀ y, dual_based_proximal_gradient_dual_F_term f A y ≠ ⊥)
    (hG : ∀ y, dual_based_proximal_gradient_dual_G_term g y ≠ ⊥) :
    sInf
        (Set.range
          (composite_model_objective
            (dual_based_proximal_gradient_dual_F_term f A)
            (dual_based_proximal_gradient_dual_G_term g))) =
      -dual_based_proximal_gradient_lagrange_dual_problem_value f g A := by
  first
  | exact _root_.DualBasedProximalGradient.infimum_eq_neg_lagrange_dual_problem_value
  | exact _root_.DualBasedProximalGradient.infimum_eq_neg_lagrange_dual_problem_value (f := f) (g := g) (A := A) (hF := hF) (hG := hG)
  | solve | apply _root_.DualBasedProximalGradient.infimum_eq_neg_lagrange_dual_problem_value <;> assumption

#print axioms recovered_5
end


end


end Recovery_F_15395e781fb3ec21a9793c79

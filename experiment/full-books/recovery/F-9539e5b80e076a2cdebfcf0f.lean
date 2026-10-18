import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Lemma_3_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9539e5b80e076a2cdebfcf0f




                                                                               

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E] {f : E → EReal}

                                                                                             
                                                                                                   
                                                                                             
                                                                                         
                                                                          
recall effective_domain
recall is_convex_function
recall subdifferential
recall subdifferential_domain
recall mem_subdifferential_domain
recall is_convex_function_of_subdifferentiable_on_convex_effective_domain

                                                                                              
                                                                                    
                                                                                       
                                                                                                   
                                                                                            
                                                                            
                                                                                           
                                                                                   

lemma recovered_0
    (hdom : Convex ℝ (effective_domain f))
    (hsubgrad : ∀ x ∈ effective_domain f, ∃ g : Module.Dual ℝ E, g ∈ subdifferential f x) :
    is_convex_function f := by
  first
  | exact _root_.is_convex_function_of_subgradient_exists_on_effective_domain
  | exact _root_.is_convex_function_of_subgradient_exists_on_effective_domain (hdom := hdom) (hsubgrad := hsubgrad)
  | solve | apply _root_.is_convex_function_of_subgradient_exists_on_effective_domain <;> assumption

#print axioms recovered_0
end



end Recovery_F_9539e5b80e076a2cdebfcf0f

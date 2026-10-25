import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_6
import ReasLib.Analysis.Convex.Subdifferential
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0ceea34ce3cdebeb488af79c




                                                                               

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

                                                                                               
                                                                        
                                                                                                
                                                                                                  
                                                                                           

                                                                              
                                                                                       
                                                                                              
                                                      
                                                                                               
                                                            

theorem recovered_0
    {f : E → EReal} (hdom : Convex ℝ (effective_domain f))
    (hsub : effective_domain f ⊆ subdifferential_domain f) :
    is_convex_function f := by
  first
  | exact _root_.is_convex_function_of_subdifferentiable_on_convex_effective_domain
  | exact _root_.is_convex_function_of_subdifferentiable_on_convex_effective_domain (f := f) (hdom := hdom) (hsub := hsub)
  | solve | apply _root_.is_convex_function_of_subdifferentiable_on_convex_effective_domain <;> assumption
  | solve | symm; apply _root_.is_convex_function_of_subdifferentiable_on_convex_effective_domain <;> assumption

#print axioms recovered_0
end



end Recovery_F_0ceea34ce3cdebeb488af79c

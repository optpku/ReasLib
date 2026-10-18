import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_7
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_5c9c17fc66faf29c2ea66b7f





                                                                               

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                                
                                                                                            
                                                                                               
                                                                                                 
                                                                                           
recall effective_domain
recall is_convex_function
recall intrinsicInterior
recall subdifferential_domain
recall subdifferential_nonempty_at_relativeInterior_point

                                                          
                                                  
                                                                                                  
                                                     

theorem recovered_0
    (f : E → EReal) (hconv : is_convex_function f) :
    intrinsicInterior ℝ (effective_domain f) ⊆ subdifferential_domain f := by
  first
  | exact _root_.relativeInterior_effective_domain_subset_subdifferential_domain
  | exact _root_.relativeInterior_effective_domain_subset_subdifferential_domain (f := f) (hconv := hconv)
  | solve | apply _root_.relativeInterior_effective_domain_subset_subdifferential_domain <;> assumption

#print axioms recovered_0
end



end Recovery_F_5c9c17fc66faf29c2ea66b7f

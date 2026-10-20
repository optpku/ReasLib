import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_7
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_6
import ReasLib.Analysis.Convex.SubdifferentialExistence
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
  | exact _root_.mem_subdifferential_domain_of_mem_intrinsicInterior_effective_domain
  | exact _root_.mem_subdifferential_domain_of_mem_intrinsicInterior_effective_domain (f := f) (hconv := hconv)
  | solve | apply _root_.mem_subdifferential_domain_of_mem_intrinsicInterior_effective_domain <;> assumption
  | solve | symm; apply _root_.mem_subdifferential_domain_of_mem_intrinsicInterior_effective_domain <;> assumption

#print axioms recovered_0
end



end Recovery_F_5c9c17fc66faf29c2ea66b7f

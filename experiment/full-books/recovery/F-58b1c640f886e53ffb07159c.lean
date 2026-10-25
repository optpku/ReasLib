import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_8
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_10
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_8
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Lemma_3_2
import ReasLib.Analysis.Convex.DirectionalDerivative
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_58b1c640f886e53ffb07159c







                                                                               

universe u

open scoped Topology

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (f : E → EReal) (x d : E)

                                                                                              
                                                                                    
                                                                                            
                                                                                             
                                                                                      
                                                                
                                       
recall is_convex_function
recall has_directional_derivative_at
recall finite_domain
recall effective_domain

                                                                                    
                                                                                             
                                                                                                  
                                                                                              
                                             
                                                                                                   
                      

theorem recovered_0
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f)) :
    ∃ ℓ : ℝ, has_directional_derivative_at f x d ℓ := by
  first
  | exact _root_.exists_real_has_directional_derivative_at_of_convex_interior_point
  | exact _root_.exists_real_has_directional_derivative_at_of_convex_interior_point (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.exists_real_has_directional_derivative_at_of_convex_interior_point <;> assumption
  | solve | symm; apply _root_.exists_real_has_directional_derivative_at_of_convex_interior_point <;> assumption

#print axioms recovered_0

theorem recovered_1
    [IsProperExtendedRealFunction f] (hconvex : is_convex_function f)
    (hx : x ∈ interior (effective_domain f)) :
    ∃ ℓ : ℝ, has_directional_derivative_at f x d ℓ := by
  first
  | exact _root_.exists_real_has_directional_derivative_at_of_proper_convex
  | exact _root_.exists_real_has_directional_derivative_at_of_proper_convex (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.exists_real_has_directional_derivative_at_of_proper_convex <;> assumption
  | solve | symm; apply _root_.exists_real_has_directional_derivative_at_of_proper_convex <;> assumption

#print axioms recovered_1
end



end Recovery_F_58b1c640f886e53ffb07159c

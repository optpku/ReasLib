import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_44
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_45
import ReasLib.Analysis.Optimization.Moreau
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c0fa3338981751996b2a8209




                                                                               

universe u

open scoped Pointwise

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

                                                                                     
                                                                          
                                                                                                  
                                                                                            
                                                                                              
         
recall conjugate_function_primal
recall prox_scaled_conjugate_sum_eq_singleton

                                                                                             
                                                                                            
                                                                                                 
                                                                                                
                                                                                            
                                                                                          

theorem recovered_0
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) (x : E) :
    prox[f] x + prox[(f∗)] x = {x} := by
  first
  | exact _root_.prox_conjugate_sum_eq_singleton
  | exact _root_.prox_conjugate_sum_eq_singleton (f := f) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (x := x)
  | solve | apply _root_.prox_conjugate_sum_eq_singleton <;> assumption
  | solve | symm; apply _root_.prox_conjugate_sum_eq_singleton <;> assumption

#print axioms recovered_0
end



end Recovery_F_c0fa3338981751996b2a8209

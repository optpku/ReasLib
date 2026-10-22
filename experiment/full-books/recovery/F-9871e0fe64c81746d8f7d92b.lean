import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_45
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_2
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_7
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_10
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_15
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_12
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_30
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_39
import ReasLib.Analysis.Convex.Conjugate.Proper
import ReasLib.Analysis.Optimization.Moreau
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9871e0fe64c81746d8f7d92b













                                                                               

noncomputable section

universe u

open InnerProductSpace (toDualMap)
open scoped Pointwise

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

                                                                                            
                                                                                         
                                                                     

                                                                         
                                                                                             
                       
                                                                                                    
                                                 
                                                                   
                                                                                           

                                                                                             
        
                                                                                                   
                                                    

                                                                                             
                                                
recall conjugate_function_primal
recall fenchel_inequality
recall conjugate_function_primal_pos_real_mul
recall pairing_eq_add_conjugate_iff_mem_subdifferential
recall isProperExtendedRealFunction_conjugate_function
recall proximal_mapping_smul_precompose_inv_smul
recall scaled_function_proper_closed_convex_of_pos
recall prox_eq_singleton_of_proper_closed_convex
recall prox_eq_singleton_iff_toDualMap_sub_mem_strongDualSubdifferential
recall prox_singleton_implies_effective_domain_and_inner_support
recall prox_eq_singleton_of_effective_domain_and_inner_support

                                                                                              
                

lemma recovered_0
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f) :
    IsProperExtendedRealFunction (f∗) := by
  first
  | exact _root_.conjugate_function_primal_proper_of_proper_convex
  | exact _root_.conjugate_function_primal_proper_of_proper_convex (f := f) (hf_proper := hf_proper) (hf_convex := hf_convex)
  | solve | apply _root_.conjugate_function_primal_proper_of_proper_convex <;> assumption
  | solve | symm; apply _root_.conjugate_function_primal_proper_of_proper_convex <;> assumption

#print axioms recovered_0

lemma recovered_1
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (lam : PosReal) (x u : E) (hprox : prox[((lam : EReal) • f)] x = {u}) :
    prox[(((lam : EReal) • f)∗)] x = {x - u} := by
  first
  | exact _root_.prox_scaled_function_conjugate_eq_singleton_residual
  | exact _root_.prox_scaled_function_conjugate_eq_singleton_residual (f := f) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (lam := lam) (x := x) (u := u) (hprox := hprox)
  | solve | apply _root_.prox_scaled_function_conjugate_eq_singleton_residual <;> assumption
  | solve | symm; apply _root_.prox_scaled_function_conjugate_eq_singleton_residual <;> assumption

#print axioms recovered_1

theorem recovered_2
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (lam : PosReal) (x : E) :
    prox[((lam : EReal) • f)] x +
      (lam : ℝ) • prox[fun y ↦ (f∗) y / (lam : EReal)] ((lam : ℝ)⁻¹ • x) = {x} := by
  first
  | exact _root_.prox_scaled_conjugate_sum_eq_singleton
  | exact _root_.prox_scaled_conjugate_sum_eq_singleton (f := f) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (lam := lam) (x := x)
  | solve | apply _root_.prox_scaled_conjugate_sum_eq_singleton <;> assumption
  | solve | symm; apply _root_.prox_scaled_conjugate_sum_eq_singleton <;> assumption

#print axioms recovered_2
end


end


end Recovery_F_9871e0fe64c81746d8f7d92b

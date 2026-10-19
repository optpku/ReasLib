import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_64
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a99e2fb95f212c57587a2a17





local notation "Λ[" a "]" => primalCounterparts a

                                                                               

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                       
                                                                          
                                                                               
                                                            
                                                                                     
                                                                                                   
                                                                     

                                                                                                  
                                                                                                 
                                                                             

                                                                                            
                                                                         
                                                                                                  
                                                                                     
                                                                                         
                                                                        
                         
                                                                                           
                                                                                            

lemma recovered_0
    (a : StrongDual ℝ E) {x : E} :
    NormedSpace.inclusionInDoubleDual ℝ E x ∈
        subdifferentialAt (fun b : StrongDual ℝ E ↦ ‖b‖) a ↔
      ∀ b : StrongDual ℝ E, ‖b‖ ≥ ‖a‖ + ((b - a) x : ℝ) := by
  first
  | exact _root_.mem_subdifferentialAt_norm_iff_eval_subgradient_inequality
  | exact _root_.mem_subdifferentialAt_norm_iff_eval_subgradient_inequality (a := a) (x := x)
  | solve | apply _root_.mem_subdifferentialAt_norm_iff_eval_subgradient_inequality <;> assumption

#print axioms recovered_0

lemma recovered_1
    (a : StrongDual ℝ E) {x : E} (hx : x ∈ Λ[a]) :
    ∀ b : StrongDual ℝ E, ‖b‖ ≥ ‖a‖ + ((b - a) x : ℝ) := by
  first
  | exact _root_.mem_primalCounterparts_implies_eval_subgradient_inequality
  | exact _root_.mem_primalCounterparts_implies_eval_subgradient_inequality (a := a) (x := x) (hx := hx)
  | solve | apply _root_.mem_primalCounterparts_implies_eval_subgradient_inequality <;> assumption

#print axioms recovered_1

lemma recovered_2
    (a : StrongDual ℝ E) {x : E}
    (hineq : ∀ b : StrongDual ℝ E, ‖b‖ ≥ ‖a‖ + ((b - a) x : ℝ)) :
    a x = ‖a‖ ∧ ‖x‖ ≤ 1 := by
  first
  | exact _root_.apply_eq_norm_and_norm_le_one_of_eval_subgradient_inequality
  | exact _root_.apply_eq_norm_and_norm_le_one_of_eval_subgradient_inequality (a := a) (x := x) (hineq := hineq)
  | solve | apply _root_.apply_eq_norm_and_norm_le_one_of_eval_subgradient_inequality <;> assumption

#print axioms recovered_2

@[simp] theorem recovered_3
    (a : StrongDual ℝ E) {x : E} :
    x ∈ Λ[a] ↔
      NormedSpace.inclusionInDoubleDual ℝ E x ∈
        subdifferentialAt (fun b : StrongDual ℝ E ↦ ‖b‖) a := by
  first
  | exact _root_.mem_primalCounterparts_iff_mem_subdifferentialAt_norm
  | exact _root_.mem_primalCounterparts_iff_mem_subdifferentialAt_norm (a := a) (x := x)
  | solve | apply _root_.mem_primalCounterparts_iff_mem_subdifferentialAt_norm <;> assumption

#print axioms recovered_3

theorem recovered_4
    (a : StrongDual ℝ E) :
    Λ[a] =
      (NormedSpace.inclusionInDoubleDual ℝ E) ⁻¹'
        subdifferentialAt (fun b : StrongDual ℝ E ↦ ‖b‖) a := by
  first
  | exact _root_.primalCounterparts_eq_preimage_subdifferentialAt_norm
  | exact _root_.primalCounterparts_eq_preimage_subdifferentialAt_norm (a := a)
  | solve | apply _root_.primalCounterparts_eq_preimage_subdifferentialAt_norm <;> assumption

#print axioms recovered_4
end



end Recovery_F_a99e2fb95f212c57587a2a17

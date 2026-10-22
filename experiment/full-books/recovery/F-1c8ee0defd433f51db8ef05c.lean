import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Proposition_10_59
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Lemma_10_61
import ReasLib.Analysis.InnerProductSpace.StrongDual
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1c8ee0defd433f51db8ef05c




local notation "Λ[" a "]" => primalCounterparts a

                                                                               

universe u

open InnerProductSpace (toDualMap)

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

                                                                                   

                
                                                                    
                                                                                     
                                                                
                                                             
                                                                       

                                                                                               
                                                                                                  
                                                                                                  
                                                                              

                                                                              
                                                                                  
                                                                                             
                                                                                           
                                                                     
                                                                                          

lemma recovered_0
    {a : E} (ha : a ≠ 0) :
    ‖‖a‖⁻¹ • a‖ = 1 := by
  first
  | exact _root_.norm_smul_inv_norm
  | exact _root_.norm_smul_inv_norm (a := a) (ha := ha)
  | solve | apply _root_.norm_smul_inv_norm <;> assumption
  | solve | symm; apply _root_.norm_smul_inv_norm <;> assumption

#print axioms recovered_0

lemma recovered_1
    {a : E} (ha : a ≠ 0) :
    (‖a‖⁻¹ • a) ∈ Λ[toDualMap ℝ E a] := by
  first
  | exact _root_.normalized_toDualMap_mem_primalCounterparts
  | exact _root_.normalized_toDualMap_mem_primalCounterparts (a := a) (ha := ha)
  | solve | apply _root_.normalized_toDualMap_mem_primalCounterparts <;> assumption
  | solve | symm; apply _root_.normalized_toDualMap_mem_primalCounterparts <;> assumption

#print axioms recovered_1

lemma recovered_2
    {a x : E} (ha : a ≠ 0) (hx : x ∈ Λ[toDualMap ℝ E a]) :
    inner ℝ (‖a‖⁻¹ • a) x = 1 := by
  first
  | exact _root_.normalized_inner_eq_one_of_mem_primalCounterparts
  | exact _root_.normalized_inner_eq_one_of_mem_primalCounterparts (a := a) (x := x) (ha := ha) (hx := hx)
  | solve | apply _root_.normalized_inner_eq_one_of_mem_primalCounterparts <;> assumption
  | solve | symm; apply _root_.normalized_inner_eq_one_of_mem_primalCounterparts <;> assumption

#print axioms recovered_2

lemma recovered_3
    {a x : E} (ha : a ≠ 0) (hx : x ∈ Λ[toDualMap ℝ E a]) :
    x = ‖a‖⁻¹ • a := by
  first
  | exact _root_.eq_normalized_of_mem_primalCounterparts_toDualMap
  | exact _root_.eq_normalized_of_mem_primalCounterparts_toDualMap (a := a) (x := x) (ha := ha) (hx := hx)
  | solve | apply _root_.eq_normalized_of_mem_primalCounterparts_toDualMap <;> assumption
  | solve | symm; apply _root_.eq_normalized_of_mem_primalCounterparts_toDualMap <;> assumption

#print axioms recovered_3

theorem recovered_4
    {a : E} (ha : a ≠ 0) :
    Λ[toDualMap ℝ E a] = ({‖a‖⁻¹ • a} : Set E) := by
  first
  | exact _root_.primalCounterparts_toDualMap_eq_singleton_normalized
  | exact _root_.primalCounterparts_toDualMap_eq_singleton_normalized (a := a) (ha := ha)
  | solve | apply _root_.primalCounterparts_toDualMap_eq_singleton_normalized <;> assumption
  | solve | symm; apply _root_.primalCounterparts_toDualMap_eq_singleton_normalized <;> assumption

#print axioms recovered_4
end



end Recovery_F_1c8ee0defd433f51db8ef05c

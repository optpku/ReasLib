import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Lemma_10_70
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import ReasLib.Analysis.Optimization.QuadraticStepRecurrence
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_43dd37e1e922995df7da4d0c




                                                                               

noncomputable section

section

                                                                                             
                                           

                                                
                                                                                                
                                                                                           
                                                         
                                                                                        
                                                           

                                                                                         
                                                                                              
                                                                                             
                                                                                                
                                                                                   


private lemma recovered_0
    {a b : ℝ} {γ : PosReal} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    (hstep : a - b ≥ (1 / (γ : ℝ)) * a ^ (2 : ℕ)) :
    1 / b - 1 / a ≥ 1 / (γ : ℝ) := by
  first
  | exact _root_.QuadraticStepRecurrence.reciprocal_step_of_quadratic_decrease
  | exact _root_.QuadraticStepRecurrence.reciprocal_step_of_quadratic_decrease (a := a) (b := b) (γ := γ) (ha := ha) (hb := hb) (hba := hba) (hstep := hstep)
  | solve | apply _root_.QuadraticStepRecurrence.reciprocal_step_of_quadratic_decrease <;> assumption
  | solve | symm; apply _root_.QuadraticStepRecurrence.reciprocal_step_of_quadratic_decrease <;> assumption

#print axioms recovered_0

lemma recovered_1
    {a : ℕ → ℝ} {γ : PosReal}
    (hstep : ∀ k : ℕ, a k - a (k + 1) ≥ (1 / (γ : ℝ)) * (a k) ^ (2 : ℕ))
    {k : ℕ} (hk : 1 ≤ k) :
    a k ≤ (γ : ℝ) / (k : ℝ) := by
  first
  | exact _root_.sequence_le_gamma_div_of_step_difference_ge_inv_mul_sq
  | exact _root_.sequence_le_gamma_div_of_step_difference_ge_inv_mul_sq (a := a) (γ := γ) (hstep := hstep) (k := k) (hk := hk)
  | solve | apply _root_.sequence_le_gamma_div_of_step_difference_ge_inv_mul_sq <;> assumption
  | solve | symm; apply _root_.sequence_le_gamma_div_of_step_difference_ge_inv_mul_sq <;> assumption

#print axioms recovered_1
end


end


end Recovery_F_43dd37e1e922995df7da4d0c

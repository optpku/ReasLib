import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_59
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_3b55b0769c809c53295d28f2






                                                                               

open scoped BigOperators

noncomputable section

section

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

                                                                                            
                                                                              

                                                                                          
                                                                                            
                                                                                               
                      
                                                                            
                                                                      

                                                                                 
                                                                                           
                          

                                                                                         
                                                                                    
                                                                                           
                         
                                          
                                                                                               
                                                                                             

theorem recovered_0
    (μ : PosReal) (x : E) :
    M[μ, fun y : E ↦ (‖y‖₁ : EReal)] x = ∑ i, M[μ, absolute_value_penalty 1] (x i) := by
  first
  | exact _root_.moreau_envelope_l1_sum_eq_sum_coordinate_moreau
  | exact _root_.moreau_envelope_l1_sum_eq_sum_coordinate_moreau (μ := μ) (x := x)
  | solve | apply _root_.moreau_envelope_l1_sum_eq_sum_coordinate_moreau <;> assumption

#print axioms recovered_0

theorem recovered_1
    (μ : PosReal) (x : E) :
    M[μ, fun y : E ↦ (‖y‖₁ : EReal)] x = ∑ i, (H[μ] (x i) : EReal) := by
  first
  | exact _root_.moreau_envelope_l1_sum_eq_sum_huber
  | exact _root_.moreau_envelope_l1_sum_eq_sum_huber (μ := μ) (x := x)
  | solve | apply _root_.moreau_envelope_l1_sum_eq_sum_huber <;> assumption

#print axioms recovered_1

theorem recovered_2
    (μ : PosReal) (x : E) :
    (M[μ, fun y : E ↦ (‖y‖₁ : EReal)] x).toReal = ∑ i, H[μ] (x i) := by
  first
  | exact _root_.moreau_envelope_l1_sum_toReal_eq_sum_huber
  | exact _root_.moreau_envelope_l1_sum_toReal_eq_sum_huber (μ := μ) (x := x)
  | solve | apply _root_.moreau_envelope_l1_sum_toReal_eq_sum_huber <;> assumption

#print axioms recovered_2
end


end


end Recovery_F_3b55b0769c809c53295d28f2

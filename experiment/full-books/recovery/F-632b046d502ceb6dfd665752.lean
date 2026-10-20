import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_1
import ReasLib.Analysis.Calculus.LSmooth
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_632b046d502ceb6dfd665752



                                                                               

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                              
                                                                                        
                                                                                            
                                                                            

                                                                                                  
                                                                   

def recovered_0 (f : E → ℝ) (D : Set E) (L : NNReal) : Prop :=
  (∀ x ∈ D, DifferentiableAt ℝ f x) ∧ LipschitzOnWith L (fderiv ℝ f) D

                                                                              
                                                                                            
                                                                                       
                                                                                          
                                                                                    

example : @recovered_0 = @_root_.is_l_smooth_on := rfl
#print axioms recovered_0

theorem recovered_1 {f : E → ℝ} {D : Set E} {L : NNReal} :
    is_l_smooth_on f D L ↔
      (∀ x ∈ D, DifferentiableAt ℝ f x) ∧
        ∀ x ∈ D, ∀ y ∈ D, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ (L : ℝ) * ‖x - y‖ := by
  first
  | exact _root_.is_l_smooth_on_iff
  | exact _root_.is_l_smooth_on_iff (f := f) (D := D) (L := L)
  | solve | apply _root_.is_l_smooth_on_iff <;> assumption

#print axioms recovered_1
end

section

open scoped Gradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

                                                                                          
                                                                                         
                                                                                      
                                                                                                  
                                   
                                                                                               
                                                                     

theorem recovered_2 {f : E → ℝ} {D : Set E} {L : NNReal} :
    is_l_smooth_on f D L ↔
      (∀ x ∈ D, DifferentiableAt ℝ f x) ∧ LipschitzOnWith L (∇ f) D := by
  first
  | exact _root_.is_l_smooth_on_iff_lipschitzOnWith_gradient
  | exact _root_.is_l_smooth_on_iff_lipschitzOnWith_gradient (f := f) (D := D) (L := L)
  | solve | apply _root_.is_l_smooth_on_iff_lipschitzOnWith_gradient <;> assumption

#print axioms recovered_2

theorem recovered_3 {f : E → ℝ} {D : Set E} {L : NNReal} :
    is_l_smooth_on f D L ↔
      (∀ x ∈ D, DifferentiableAt ℝ f x) ∧
        ∀ x ∈ D, ∀ y ∈ D,
          ‖∇ f x - ∇ f y‖ ≤ (L : ℝ) * ‖x - y‖ := by
  first
  | exact _root_.is_l_smooth_on_iff_forall_norm_sub_le
  | exact _root_.is_l_smooth_on_iff_forall_norm_sub_le (f := f) (D := D) (L := L)
  | solve | apply _root_.is_l_smooth_on_iff_forall_norm_sub_le <;> assumption

#print axioms recovered_3
end


end


end Recovery_F_632b046d502ceb6dfd665752

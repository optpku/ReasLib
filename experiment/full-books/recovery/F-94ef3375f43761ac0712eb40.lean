import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Lemma_12_15
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_14
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_15
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Lemma_12_5
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_94ef3375f43761ac0712eb40






                                                                               

noncomputable section

open scoped BigOperators Gradient

universe u

section

variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {p : ℕ}

variable (f : E → EReal) (g : Fin p → E → EReal) (σ : PosReal)
variable (hf_proper : IsProperExtendedRealFunction f) (hf_closed : LowerSemicontinuous f)
variable (hf_strong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal))
variable (hg_proper : ∀ j : Fin p, IsProperExtendedRealFunction (g j))
variable (hg_closed : ∀ j : Fin p, LowerSemicontinuous (g j))
variable (hg_convex : ∀ j : Fin p, is_convex_function (g j))

include hf_proper hf_closed hf_strong hg_proper hg_closed hg_convex

recall dual_block_proximal_gradient_dual_step
recall dual_block_proximal_gradient_primal_y_step
recall dual_based_proximal_gradient_dual_step_iff_mem_dual_proximal_gradient_primal_y_step

                                                                                          
                                                                                                 
                     

                                                                       
                                                                                            
              
                                                                                                  
                  
                                                                                      
                            

                                                                                                 
           
                                                                                               
                                         

                                                                                            
                                                                                            
                                                                                             
                                                                                                 
                                                                                    
                              

theorem recovered_0
    (i : Fin p) (yNext v : Fin p → E) :
    yNext ∈ dual_block_proximal_gradient_dual_step
        (fun j z ↦ ((g j)∗) (-z))
        (∇ fun z : E ↦ (((f∗) z).toReal))
        σ
        i
        v ↔
      yNext ∈ dual_block_proximal_gradient_primal_y_step
        g
        σ
        ((∇ fun z : E ↦ (((f∗) z).toReal)) (∑ j : Fin p, v j))
        v
        i := by
  first
  | exact _root_.DualBlockProximalGradient.mem_primalYStep_iff
  | exact _root_.DualBlockProximalGradient.mem_primalYStep_iff (i := i) (yNext := yNext) (v := v)
  | solve | apply _root_.DualBlockProximalGradient.mem_primalYStep_iff <;> assumption
  | solve | symm; apply _root_.DualBlockProximalGradient.mem_primalYStep_iff <;> assumption

#print axioms recovered_0

theorem recovered_1
    (i : Fin p) (yNext v : Fin p → E) :
    yNext ∈ dual_block_proximal_gradient_dual_step
        (fun j z ↦ ((g j)∗) (-z))
        (∇ fun z : E ↦ (((f∗) z).toReal))
        σ
        i
        v ↔
      yNext ∈ (fun yiNext ↦ block_coordinate_update v i (yiNext - v i)) ''
        ((fun z : E ↦
            v i - (σ : ℝ) • ((∇ fun x : E ↦ (((f∗) x).toReal)) (∑ j : Fin p, v j)) +
              (σ : ℝ) • z) ''
          prox[(((σ⁻¹ : PosReal) : EReal) • (g i))]
            (((∇ fun x : E ↦ (((f∗) x).toReal)) (∑ j : Fin p, v j)) - (σ⁻¹ : ℝ) • v i)) := by
  first
  | exact _root_.dual_block_proximal_gradient_dual_step_iff_mem_update_image_scaled_prox
  | exact _root_.dual_block_proximal_gradient_dual_step_iff_mem_update_image_scaled_prox (i := i) (yNext := yNext) (v := v)
  | solve | apply _root_.dual_block_proximal_gradient_dual_step_iff_mem_update_image_scaled_prox <;> assumption
  | solve | symm; apply _root_.dual_block_proximal_gradient_dual_step_iff_mem_update_image_scaled_prox <;> assumption

#print axioms recovered_1
omit hf_proper hf_closed hf_strong hg_proper hg_closed hg_convex

end


end


end Recovery_F_94ef3375f43761ac0712eb40

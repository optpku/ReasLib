import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_1
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_1
import ReasLib.Analysis.Optimization.DualProximalGradient
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_5c26ce60b3795c1edb0796e5




                                                                               

universe u v

noncomputable section

open scoped Gradient

section

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

                                                                                 

                                                             
                                                                                       
                                                                                
                                                                                     
                                                          
                                                                                 
                   

                                                                                             
                                                                                              
                                                                                                  
                                                                                                  
                                                                                              
                                                                            

                                                                                              
                                                                                                
                                               

                                                                                      

def recovered_0
    (A : E →L[ℝ] V) (σ : PosReal) : ℝ :=
  ‖A‖ ^ (2 : ℕ) / (σ : ℝ)

                                                                                             
                                                   
                                                                               

example : @recovered_0 = (by first | exact @_root_.dual_based_proximal_gradient_dual_lipschitz_constant | (apply _root_.dual_based_proximal_gradient_dual_lipschitz_constant <;> assumption) | (intros; apply _root_.dual_based_proximal_gradient_dual_lipschitz_constant <;> assumption)) := rfl
#print axioms recovered_0
abbrev dual_based_proximal_gradient_dual_lipschitz_constant
    (A : E →L[ℝ] V) (σ : PosReal) : ℝ :=
  ‖A‖ ^ (2 : ℕ) / (σ : ℝ)

                                                                                             
                                                   
                                                                               

theorem recovered_1
    (A : E →L[ℝ] V) (σ : PosReal) :
    dual_based_proximal_gradient_dual_lipschitz_constant A σ =
      ‖A‖ ^ (2 : ℕ) / (σ : ℝ) := by
  exact rfl
#print axioms recovered_1
alias «dual_based_proximal_gradient_dual_lipschitz_constant_eq» := recovered_1

abbrev recovered_2
    (A : E →L[ℝ] V) (σ : PosReal) :=
  { L : PosReal // dual_based_proximal_gradient_dual_lipschitz_constant A σ ≤ (L : ℝ) }


example : @recovered_2 = (by first | exact @_root_.DualBasedProximalGradientDualStepsizeParameter | (apply _root_.DualBasedProximalGradientDualStepsizeParameter <;> assumption) | (intros; apply _root_.DualBasedProximalGradientDualStepsizeParameter <;> assumption)) := rfl
#print axioms recovered_2
abbrev DualBasedProximalGradientDualStepsizeParameter
    (A : E →L[ℝ] V) (σ : PosReal) :=
  { L : PosReal // dual_based_proximal_gradient_dual_lipschitz_constant A σ ≤ (L : ℝ) }

namespace DualBasedProximalGradientDualStepsizeParameter

                                         
                                                                                            
                                                                                  

theorem recovered_3
    {A : E →L[ℝ] V} {σ : PosReal}
    (L : DualBasedProximalGradientDualStepsizeParameter A σ) :
    dual_based_proximal_gradient_dual_lipschitz_constant A σ ≤ (L : ℝ) := by
  exact L.2
#print axioms DualBasedProximalGradientDualStepsizeParameter.recovered_3
alias «lower_bound» := DualBasedProximalGradientDualStepsizeParameter.recovered_3
end DualBasedProximalGradientDualStepsizeParameter

                                                                                              
                                                                                               
                   

def recovered_4
    (G : V → EReal) (gradF : V → V) (L : PosReal) (yk : V) : Set V :=
  prox[((((1 / L : PosReal) : EReal) • G))] (yk - (1 / L : ℝ) • gradF yk)

                                                                                              
                                                                                       
                                                                                                 
                                             

example : @recovered_4 = (by first | exact @_root_.dual_based_proximal_gradient_dual_step | (apply _root_.dual_based_proximal_gradient_dual_step <;> assumption) | (intros; apply _root_.dual_based_proximal_gradient_dual_step <;> assumption)) := rfl
#print axioms recovered_4
abbrev dual_based_proximal_gradient_dual_step
    (G : V → EReal) (gradF : V → V) (L : PosReal) (yk : V) : Set V :=
  prox[((((1 / L : PosReal) : EReal) • G))] (yk - (1 / L : ℝ) • gradF yk)

                                                                                              
                                                                                       
                                                                                                 
                                             

@[simp] theorem recovered_5
    {G : V → EReal} {gradF : V → V} {L : PosReal} {yk yNext : V} :
    yNext ∈ dual_based_proximal_gradient_dual_step G gradF L yk ↔
      yNext ∈ prox[((((1 / L : PosReal) : EReal) • G))]
        (yk - (1 / L : ℝ) • gradF yk) := by
  exact Iff.rfl
#print axioms recovered_5
alias «mem_dual_based_proximal_gradient_dual_step_iff» := recovered_5

class recovered_structure_6
    (F G : V → EReal) [InnerProductSpace ℝ V] [CompleteSpace V]
    {A : E →L[ℝ] V} {σ : PosReal}
    (L : DualBasedProximalGradientDualStepsizeParameter A σ)
    (y : ℕ → V) (y0 : V) : Prop where
  zero_eq : y 0 = y0
  trajectory : is_proximal_gradient_trajectory F G y (fun _ ↦ (L : PosReal))

                                                                               
                                                     
                                                                                               

theorem recovered_structure_equivalence_6 (F G : V → EReal) [InnerProductSpace ℝ V] [CompleteSpace V] {A : E →L[ℝ] V} {σ : PosReal} (L : DualBasedProximalGradientDualStepsizeParameter A σ) (y : ℕ → V) (y0 : V) : recovered_structure_6 (F := F) (G := G) (A := A) (σ := σ) (L := L) (y := y) (y0 := y0) ↔ (_root_.is_dual_based_proximal_gradient_dual_trajectory F G L y y0) := by
  constructor
  · intro h; exact ⟨h.zero_eq, h.trajectory⟩
  · intro h; exact ⟨h.zero_eq, h.trajectory⟩
#print axioms recovered_structure_equivalence_6
abbrev is_dual_based_proximal_gradient_dual_trajectory := @recovered_structure_6

theorem recovered_7
    {F G : V → EReal} [InnerProductSpace ℝ V] [CompleteSpace V]
    {A : E →L[ℝ] V} {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A σ}
    {y : ℕ → V} {y0 : V}
    (h : is_dual_based_proximal_gradient_dual_trajectory F G L y y0) :
    y 0 = y0 := by
  exact h.zero_eq
#print axioms recovered_7
alias «is_dual_based_proximal_gradient_dual_trajectory_zero» := recovered_7

theorem recovered_8
    {F G : V → EReal} [InnerProductSpace ℝ V] [CompleteSpace V]
    {A : E →L[ℝ] V} {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A σ}
    {y : ℕ → V} {y0 : V}
    (h : is_dual_based_proximal_gradient_dual_trajectory F G L y y0)
    (k : ℕ) :
    y k ∈ interior (effective_domain F) ∧
      y (k + 1) ∈ proximal_gradient_step F G (y k) (L : PosReal) := by
  exact h.trajectory k
#print axioms recovered_8
alias «is_dual_based_proximal_gradient_dual_trajectory_step» := recovered_8
end

section

variable {V : Type v}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

                                                                                             
                                
                                                                                                 
                                                              

theorem recovered_9
    (F G : V → EReal) (L : PosReal)
    (yk : V) :
    dual_based_proximal_gradient_dual_step
        G
        (fun y : V ↦ ∇ (fun z : V ↦ (F z).toReal) y)
        L
        yk =
      proximal_gradient_step F G yk L := by
  exact rfl
#print axioms recovered_9
alias «dual_based_proximal_gradient_dual_step_eq_proximal_gradient_step» := recovered_9

theorem is_dual_based_proximal_gradient_dual_trajectory.recovered_10
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : V → EReal} {A : E →L[ℝ] V} {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A σ}
    {y : ℕ → V} {y0 : V}
    (h : is_dual_based_proximal_gradient_dual_trajectory F G L y y0) :
    is_proximal_gradient_trajectory F G y (fun _ ↦ (L : PosReal)) := by
  exact h.trajectory
#print axioms is_dual_based_proximal_gradient_dual_trajectory.recovered_10
alias «is_dual_based_proximal_gradient_dual_trajectory».«toIsProximalGradientTrajectory» := is_dual_based_proximal_gradient_dual_trajectory.recovered_10
end

section

variable {E : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                           
                

theorem recovered_11
    (σ : PosReal) :
    dual_based_proximal_gradient_dual_lipschitz_constant
        (ContinuousLinearMap.id ℝ E) σ ≤ ((σ⁻¹ : PosReal) : ℝ) := by
  rw [dual_based_proximal_gradient_dual_lipschitz_constant_eq]
  have hid_norm_le : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  have hid_sq_le : ‖ContinuousLinearMap.id ℝ E‖ ^ (2 : ℕ) ≤ 1 := by
    nlinarith [norm_nonneg (ContinuousLinearMap.id ℝ E), hid_norm_le]
  have hσ : 0 < (σ : ℝ) := σ.2
  have hdiv : ‖ContinuousLinearMap.id ℝ E‖ ^ (2 : ℕ) / (σ : ℝ) ≤ 1 / (σ : ℝ) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hid_sq_le (inv_nonneg.mpr hσ.le)
  simpa [one_div] using hdiv
#print axioms recovered_11
alias «dual_based_proximal_gradient_identity_stepsize_parameter_lower_bound» := recovered_11

abbrev recovered_12
    (σ : PosReal) :
    DualBasedProximalGradientDualStepsizeParameter
      (ContinuousLinearMap.id ℝ E) σ :=
  ⟨σ⁻¹, dual_based_proximal_gradient_identity_stepsize_parameter_lower_bound σ⟩


example : @recovered_12 = (by first | exact @_root_.dual_based_proximal_gradient_identity_stepsize_parameter | (apply _root_.dual_based_proximal_gradient_identity_stepsize_parameter <;> assumption) | (intros; apply _root_.dual_based_proximal_gradient_identity_stepsize_parameter <;> assumption)) := rfl
#print axioms recovered_12
abbrev dual_based_proximal_gradient_identity_stepsize_parameter
    (σ : PosReal) :
    DualBasedProximalGradientDualStepsizeParameter
      (ContinuousLinearMap.id ℝ E) σ :=
  ⟨σ⁻¹, dual_based_proximal_gradient_identity_stepsize_parameter_lower_bound σ⟩

end


end


end Recovery_F_5c26ce60b3795c1edb0796e5

import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Example_10_48
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_90d2e54b1c4a3221a8a89183





                                                                               

noncomputable section

universe u v

section

variable {E : Type u} {F : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

                                                                                                
                                                                                          
                                                                
                                                                                           
                                                                                                 
                                                                                                 
                                                                                 

                                                                                        
                              

def recovered_0 (A : E →L[ℝ] F) (b : F) : E → ℝ :=
  fun x ↦ ‖A x + b‖

                                                               
                                

example : @recovered_0 = @_root_.affine_norm := rfl
#print axioms recovered_0

def recovered_1 (A : E →L[ℝ] F) (b : F) (μ : PosReal) :
    E → ℝ :=
  fun x ↦ norm_smooth_approximation μ (A x + b)

                                                                                 
                                    

example : @recovered_1 = @_root_.affine_norm_smooth_approximation := rfl
#print axioms recovered_1

@[simp] theorem recovered_2
    (A : E →L[ℝ] F) (b : F) (μ : PosReal) (x : E) :
    affine_norm_smooth_approximation A b μ x =
      Real.sqrt (‖A x + b‖ ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ)) - μ := by
  first
  | exact _root_.affine_norm_smooth_approximation_apply
  | exact _root_.affine_norm_smooth_approximation_apply (A := A) (b := b) (μ := μ) (x := x)
  | solve | apply _root_.affine_norm_smooth_approximation_apply <;> assumption

#print axioms recovered_2
end

section

variable {E : Type u} {F : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [ProperSpace F]

                                                                                       
                                                                                            
                                                                             
                                                                                               
                                                                                 
                                 
                                                                               

theorem recovered_3
    (A : E →L[ℝ] F) (b : F) (μ : PosReal) :
    IsSmoothApproximationNonneg
      (affine_norm A b)
      (affine_norm_smooth_approximation A b μ)
      (‖A‖₊ ^ (2 : ℕ))
      1
      μ := by
  first
  | exact _root_.affine_norm_smooth_approximation_is_smooth_approximation
  | exact _root_.affine_norm_smooth_approximation_is_smooth_approximation (A := A) (b := b) (μ := μ)
  | solve | apply _root_.affine_norm_smooth_approximation_is_smooth_approximation <;> assumption

#print axioms recovered_3
end


end


end Recovery_F_90d2e54b1c4a3221a8a89183

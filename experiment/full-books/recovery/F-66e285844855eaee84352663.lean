import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Lemma_9_4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_66e285844855eaee84352663




                                                                               

universe u

open scoped Gradient

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {C : Set E} {ω : E → EReal} {σ : ℝ}

                                                                                         
                                                                                            
                                                                                      
                                                                                            
                                                                                                  

                                                                                         
                                                                                        
                                                                                               
                                                                                                  
                                                                                                  
         
                                                                                         
                                                                                              
                                             
                      

theorem recovered_0
    (hω : IsBregmanPotentialOn ω C σ) (x y : E)
    (hx : x ∈ C) (hyC : y ∈ C) (hy_subgrad : y ∈ subdifferential_domain ω)
    (hy_diff : DifferentiableAt ℝ (fun z ↦ (ω z).toReal) y) :
    B[ω] x y ≥ (σ / 2) * ‖x - y‖ ^ (2 : ℕ) := by
  first
  | exact _root_.bregmanDistance_lower_quadratic_bound
  | exact _root_.bregmanDistance_lower_quadratic_bound (hω := hω) (x := x) (y := y) (hx := hx) (hyC := hyC) (hy_subgrad := hy_subgrad) (hy_diff := hy_diff)
  | solve | apply _root_.bregmanDistance_lower_quadratic_bound <;> assumption

#print axioms recovered_0

theorem recovered_1
    (hω : IsBregmanPotentialOn ω C σ) (x y : E)
    (hx : x ∈ C) (hyC : y ∈ C) (hy_subgrad : y ∈ subdifferential_domain ω)
    (hy_diff : DifferentiableAt ℝ (fun z ↦ (ω z).toReal) y) :
    0 ≤ B[ω] x y := by
  first
  | exact _root_.bregmanDistance_nonneg_of_mem_subdifferential_domain
  | exact _root_.bregmanDistance_nonneg_of_mem_subdifferential_domain (hω := hω) (x := x) (y := y) (hx := hx) (hyC := hyC) (hy_subgrad := hy_subgrad) (hy_diff := hy_diff)
  | solve | apply _root_.bregmanDistance_nonneg_of_mem_subdifferential_domain <;> assumption

#print axioms recovered_1

theorem recovered_2
    (hω : IsBregmanPotentialOn ω C σ) (x y : E)
    (hx : x ∈ C) (hyC : y ∈ C) (hy_subgrad : y ∈ subdifferential_domain ω)
    (hy_diff : DifferentiableAt ℝ (fun z ↦ (ω z).toReal) y) :
    B[ω] x y = 0 ↔ x = y := by
  first
  | exact _root_.bregmanDistance_eq_zero_iff_eq_of_mem_subdifferential_domain
  | exact _root_.bregmanDistance_eq_zero_iff_eq_of_mem_subdifferential_domain (hω := hω) (x := x) (y := y) (hx := hx) (hyC := hyC) (hy_subgrad := hy_subgrad) (hy_diff := hy_diff)
  | solve | apply _root_.bregmanDistance_eq_zero_iff_eq_of_mem_subdifferential_domain <;> assumption

#print axioms recovered_2
end


end


end Recovery_F_66e285844855eaee84352663

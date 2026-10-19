import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Text_9_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e7f542bc3ac83d603a1d4c88



                                                                               

open scoped Gradient

noncomputable section

                                                                                          
                                                                                          
                                                                                    

                                                                                             
                                                                                            
           
                                                                                         
                                                                 

@[simp] theorem recovered_0 (ω : ℝ → ℝ) (x y : ℝ) :
    B[ω] x y = ω x - ω y - deriv ω y * (x - y) := by
  first
  | exact _root_.bregmanDistance_apply_real_deriv
  | exact _root_.bregmanDistance_apply_real_deriv (ω := ω) (x := x) (y := y)
  | solve | apply _root_.bregmanDistance_apply_real_deriv <;> assumption

#print axioms recovered_0

theorem recovered_1 :
    ∃ (ω : ℝ → ℝ) (x y : ℝ),
      StrictConvexOn ℝ Set.univ ω ∧
        B[ω] x y ≠ B[ω] y x := by
  first
  | exact _root_.exists_strictly_convex_bregman_asymmetric_pair
  | solve | apply _root_.exists_strictly_convex_bregman_asymmetric_pair <;> assumption

#print axioms recovered_1


end


end Recovery_F_e7f542bc3ac83d603a1d4c88

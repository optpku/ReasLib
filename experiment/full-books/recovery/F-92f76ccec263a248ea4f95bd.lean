import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_39
import ReasLib.LinearAlgebra.LinearMap
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_92f76ccec263a248ea4f95bd



                                                                               

universe u v

section

variable {E : Type u} {V : Type v}
variable [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
variable (f : E → V)

                                                                                                
                                                         
#check (E →ₗ[ℝ] V)

                                                                                             
                                                                                                
recall IsLinearMap.mk'
recall LinearMap.isLinear

                                                                                              
                                                                                               
                                                                                             
               
                                                                                               
                      

theorem recovered_0 :
    IsLinearMap ℝ f ↔
      ∀ (x y : E) (α β : ℝ),
        f (α • x + β • y) = α • f x + β • f y := by
  first
  | exact _root_.IsLinearMap.iff_map_linear_combination
  | solve | apply _root_.IsLinearMap.iff_map_linear_combination <;> assumption
  | solve | symm; apply _root_.IsLinearMap.iff_map_linear_combination <;> assumption

#print axioms recovered_0
end



end Recovery_F_92f76ccec263a248ea4f95bd

import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_10
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_db184e999b21bdc5edf6d87d






                                                                               

universe u

open scoped Topology
open Module.Dual

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                      
                                                                                                
                                                                            
recall support_function
recall directional_derivative
recall is_convex_function
recall subdifferential
recall finite_domain
recall directional_derivative_isGreatest_subgradient_pairings_at_interior_point
recall support_function_eq_of_isGreatest_image
recall properExtendedRealFunctionOfConvexInteriorFiniteDomain

                                        
                                                                                  
                                                                                             
                                                                                           
                                                                                                
                                                               
                                                                                               
                                                                                               
                                                                  

theorem recovered_0
    {f : E → EReal} {x d : E} (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f)) :
    directional_derivative f x d = support_function (∂f(x)) (eval ℝ E d) := by
  first
  | exact _root_.directional_derivative_eq_support_subdifferential
  | exact _root_.directional_derivative_eq_support_subdifferential (f := f) (x := x) (d := d) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.directional_derivative_eq_support_subdifferential <;> assumption

#print axioms recovered_0
end



end Recovery_F_db184e999b21bdc5edf6d87d

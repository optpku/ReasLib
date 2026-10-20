import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_13
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_9
import ReasLib.Analysis.Convex.SupportFunction
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a360e6e0962e83f6d3dee35a




                                                                               

universe u

open Matrix

noncomputable section

                                                                                   
                                                                                                 
                                                                                                   
                                                                                            
            
                                                                                             
                                                                                            
                                      

theorem recovered_0 {n : ℕ} (y : Fin n → ℝ) :
    support_function (stdSimplex ℝ (Fin n)) (dotProductEquiv ℝ (Fin n) y) =
      ⨆ i : Fin n, (y i : EReal) := by
  first
  | exact _root_.support_function_unit_simplex_eq_coordinate_max
  | exact _root_.support_function_unit_simplex_eq_coordinate_max (n := n) (y := y)
  | solve | apply _root_.support_function_unit_simplex_eq_coordinate_max <;> assumption
  | solve | symm; apply _root_.support_function_unit_simplex_eq_coordinate_max <;> assumption

#print axioms recovered_0
end



end Recovery_F_a360e6e0962e83f6d3dee35a

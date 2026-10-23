import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_17
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_18
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_4
import ReasLib.Analysis.Convex.Function
import ReasLib.Analysis.Convex.StrongDualSubdifferential
import ReasLib.Analysis.Convex.SubdifferentialSum
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_7e397d413f0224ed8ebd85ad





                                                                               

open scoped BigOperators Pointwise

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                                 
                                                                                              
                                                                                              
                
recall subdifferentialAt
recall is_convex_function_iff_convexOn_toReal
recall strongDualSubdifferential_finset_sum_eq_sum_of_nonempty_iInter_relativeInterior

                                                                                    
                                                                                        
                                                                                                
                                                               
                                                                                                 
                                                                                              

theorem recovered_0
    {m : ℕ} (f : Fin m → E → ℝ) (x : E)
    (hconvex : ∀ i : Fin m, ConvexOn ℝ Set.univ (f i)) :
    subdifferentialAt (fun y ↦ ∑ i : Fin m, f i y) x =
      ∑ i : Fin m, subdifferentialAt (f i) x := by
  first
  | exact _root_.subdifferentialAt_finset_sum_eq_sum_subdifferentialAt
  | exact _root_.subdifferentialAt_finset_sum_eq_sum_subdifferentialAt (m := m) (f := f) (x := x) (hconvex := hconvex)
  | solve | apply _root_.subdifferentialAt_finset_sum_eq_sum_subdifferentialAt <;> assumption
  | solve | symm; apply _root_.subdifferentialAt_finset_sum_eq_sum_subdifferentialAt <;> assumption

#print axioms recovered_0
end



end Recovery_F_7e397d413f0224ed8ebd85ad

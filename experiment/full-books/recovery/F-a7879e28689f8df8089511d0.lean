import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_2
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_2
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_2
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_3
import ReasLib.Analysis.Convex.Subdifferential
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a7879e28689f8df8089511d0





                                                                               

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

                                                                                                   
                                                                               
                                                                                                    
                                                                                           
              
                                                                                                  
                                                                                               
                                                             

theorem recovered_0 (S : Set E) (x : E) :
    subdifferential (extendedIndicator S) x = normal_cone S x := by
  first
  | exact _root_.subdifferential_extended_indicator_eq_normal_cone
  | exact _root_.subdifferential_extended_indicator_eq_normal_cone (S := S) (x := x)
  | solve | apply _root_.subdifferential_extended_indicator_eq_normal_cone <;> assumption
  | solve | symm; apply _root_.subdifferential_extended_indicator_eq_normal_cone <;> assumption

#print axioms recovered_0
end



end Recovery_F_a7879e28689f8df8089511d0

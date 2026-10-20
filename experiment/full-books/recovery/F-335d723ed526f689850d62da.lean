import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_10
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_9
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import ReasLib.Analysis.Convex.SupportFunction
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_335d723ed526f689850d62da




                                                                               

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

                                                                         
                                                                                              
                                                                        
                                                                                         
                                                                                       

theorem recovered_0 (s : Finset E) (hs : s.Nonempty) (y : Module.Dual ℝ E) :
    support_function (s : Set E) y = s.sup' hs (fun b ↦ (y b : EReal)) := by
  first
  | exact _root_.SupportFunction.support_function_finset_eq_sup'
  | exact _root_.SupportFunction.support_function_finset_eq_sup' (s := s) (hs := hs) (y := y)
  | solve | apply _root_.SupportFunction.support_function_finset_eq_sup' <;> assumption
  | solve | symm; apply _root_.SupportFunction.support_function_finset_eq_sup' <;> assumption

#print axioms recovered_0
end



end Recovery_F_335d723ed526f689850d62da

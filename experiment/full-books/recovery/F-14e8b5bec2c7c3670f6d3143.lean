import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_2
import ReasLib.Algebra.Group.EvenFunction
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_14e8b5bec2c7c3670f6d3143



                                                                               

                                                                                          
                                                                                        
                                                                      
recall Function.Even

                                                                                         
                                

theorem recovered_0 {n : ℕ} (f : (Fin n → ℝ) → EReal) :
    Function.Even f ↔ ∀ x, f x = f (-x) := by
  first
  | exact _root_.Function.even_iff_forall_eq_neg
  | exact _root_.Function.even_iff_forall_eq_neg (n := n) (f := f)
  | solve | apply _root_.Function.even_iff_forall_eq_neg <;> assumption

#print axioms recovered_0



end Recovery_F_14e8b5bec2c7c3670f6d3143

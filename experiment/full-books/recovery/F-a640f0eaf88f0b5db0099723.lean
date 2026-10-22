import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_0_2
import ReasLib.Analysis.Series.PSeries
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a640f0eaf88f0b5db0099723



                                                                               

                                                                                          
                                                                  
                                                                                          
                                                       
recall summable_nat_add_iff
recall Real.summable_one_div_nat_pow

                                                                           

theorem recovered_0 :
    Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ (2 : ℕ)) := by
  first
  | exact _root_.one_div_nat_sq_summable_from_one
  | solve | apply _root_.one_div_nat_sq_summable_from_one <;> assumption
  | solve | symm; apply _root_.one_div_nat_sq_summable_from_one <;> assumption

#print axioms recovered_0



end Recovery_F_a640f0eaf88f0b5db0099723

import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_19
import ReasLib.Analysis.Normed.Lp.PiLp
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b90014071e94f69bc0c60773



                                                                               

open scoped BigOperators

section

variable {n : ℕ} {p : ℝ}

                                                                                            
                                                                                                 
                                                                                    
recall PiLp.norm_eq_sum

                                                                                                  
                                                                                                 
                      
                                                                                         

theorem recovered_0 (hp : 1 ≤ p) (x : Fin n → ℝ) :
    ‖WithLp.toLp (ENNReal.ofReal p) x‖ = (∑ i, |x i| ^ p) ^ (1 / p) := by
  first
  | exact _root_.WithLp.norm_toLp_eq_sum_abs_rpow
  | exact _root_.WithLp.norm_toLp_eq_sum_abs_rpow (hp := hp) (x := x)
  | solve | apply _root_.WithLp.norm_toLp_eq_sum_abs_rpow <;> assumption
  | solve | symm; apply _root_.WithLp.norm_toLp_eq_sum_abs_rpow <;> assumption

#print axioms recovered_0
end



end Recovery_F_b90014071e94f69bc0c60773

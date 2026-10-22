import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_36
import ReasLib.Analysis.Normed.Lp.PiLp
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_7c954ed489d921bbf59fdc26



                                                                               

universe u

open scoped BigOperators

section

variable {m : ℕ} {p : ℝ}
variable {E : Fin m → Type u}
variable [∀ i, NormedAddCommGroup (E i)]

                                                                                           
                                                                                            
                  
recall PiLp.norm_eq_sum

                                                                                                 
                                                                                                 
                          
                                                                                                 
                

theorem recovered_0 (hp : 1 ≤ p) (u : ∀ i : Fin m, E i) :
    ‖WithLp.toLp (ENNReal.ofReal p) u‖ = (∑ i, ‖u i‖ ^ p) ^ (1 / p) := by
  first
  | exact _root_.WithLp.norm_toLp_eq_sum_component_norm_rpow
  | exact _root_.WithLp.norm_toLp_eq_sum_component_norm_rpow (hp := hp) (u := u)
  | solve | apply _root_.WithLp.norm_toLp_eq_sum_component_norm_rpow <;> assumption
  | solve | symm; apply _root_.WithLp.norm_toLp_eq_sum_component_norm_rpow <;> assumption

#print axioms recovered_0
end



end Recovery_F_7c954ed489d921bbf59fdc26

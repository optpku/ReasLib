import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_4
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Corollary_2_1
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_1
import ReasLib.Analysis.Optimization.Proximal
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_aeff722e813db4be90228a57






                                                                               

universe u

section

variable {E : Type u}
variable [NormedAddCommGroup E] [ProperSpace E]

                                                                                              
                                                                                             

                                                                                              
                                                                                     

                                                                                             
                                                                                          

                                                                                               
                                                                                                
omit [ProperSpace E] in
                                                                                                  

theorem recovered_0
    {f : E → EReal} (hf_closed : LowerSemicontinuous f) (x : E) :
    LowerSemicontinuous (proximal_objective f x) := by
  first
  | exact _root_.lowerSemicontinuous_proximal_objective
  | exact _root_.lowerSemicontinuous_proximal_objective (f := f) (hf_closed := hf_closed) (x := x)
  | solve | apply _root_.lowerSemicontinuous_proximal_objective <;> assumption
  | solve | symm; apply _root_.lowerSemicontinuous_proximal_objective <;> assumption

#print axioms recovered_0

theorem recovered_1
    (f : E → EReal) (hf_closed : LowerSemicontinuous f) (x : E)
    (hcoercive : IsCoerciveExtendedRealFunction (proximal_objective f x)) :
    (prox[f] x).Nonempty := by
  first
  | exact _root_.prox_nonempty_of_closed_and_proximal_objective_coercive
  | exact _root_.prox_nonempty_of_closed_and_proximal_objective_coercive (f := f) (hf_closed := hf_closed) (x := x) (hcoercive := hcoercive)
  | solve | apply _root_.prox_nonempty_of_closed_and_proximal_objective_coercive <;> assumption
  | solve | symm; apply _root_.prox_nonempty_of_closed_and_proximal_objective_coercive <;> assumption

#print axioms recovered_1
end



end Recovery_F_aeff722e813db4be90228a57

import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_7
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_42
import ReasLib.Analysis.Normed.Dual
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1f199d4e2acc0d6b709e5a77



                                                                               

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [Nontrivial E]

                                                                                                   
                                                                                                 
                                                                                                
                                                               
                                                                                                  
                                                                                               
                                                       

theorem recovered_0 (y : Module.Dual ℝ E) :
    IsGreatest (y '' Metric.sphere (0 : E) 1) (dualNorm y) := by
  first
  | exact _root_.dualNorm_isGreatest_on_unit_sphere
  | exact _root_.dualNorm_isGreatest_on_unit_sphere (y := y)
  | solve | apply _root_.dualNorm_isGreatest_on_unit_sphere <;> assumption
  | solve | symm; apply _root_.dualNorm_isGreatest_on_unit_sphere <;> assumption

#print axioms recovered_0
end



end Recovery_F_1f199d4e2acc0d6b709e5a77

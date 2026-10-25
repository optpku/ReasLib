import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_42
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Lemma_1_1
import Mathlib.Tactic.Recall
import ReasLib.Analysis.Normed.Dual
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_6294c0fefce19aa4da75ff05




                                                                               

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                                
                                                                               
recall dualNorm

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                            

theorem recovered_0 (y : Module.Dual ℝ E) :
    IsGreatest (y '' Metric.closedBall (0 : E) 1) (dualNorm y) := by
  first
  | exact _root_.dualNorm_isGreatest_on_closedBall
  | exact _root_.dualNorm_isGreatest_on_closedBall (y := y)
  | solve | apply _root_.dualNorm_isGreatest_on_closedBall <;> assumption
  | solve | symm; apply _root_.dualNorm_isGreatest_on_closedBall <;> assumption

#print axioms recovered_0

theorem recovered_1 (y : Module.Dual ℝ E) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ dualNorm y = y x := by
  first
  | exact _root_.exists_dualNorm_eq_apply
  | exact _root_.exists_dualNorm_eq_apply (y := y)
  | solve | apply _root_.exists_dualNorm_eq_apply <;> assumption
  | solve | symm; apply _root_.exists_dualNorm_eq_apply <;> assumption

#print axioms recovered_1
end


end


end Recovery_F_6294c0fefce19aa4da75ff05

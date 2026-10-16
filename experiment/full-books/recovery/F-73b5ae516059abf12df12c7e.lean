import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Lemma_1_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_73b5ae516059abf12df12c7e



-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-  The dual norm of a linear functional, realized as the operator norm of the associated
continuous linear functional. -/

def recovered_0 (y : Module.Dual ℝ E) : ℝ :=
  ‖y‖

/-  The dual norm agrees with the operator norm of the associated continuous linear functional. -/

example : @recovered_0 = @_root_.dualNorm := rfl
#print axioms recovered_0

theorem recovered_1 (y : Module.Dual ℝ E) :
    dualNorm y = ‖y.toContinuousLinearMap‖ := by
  first
  | exact _root_.dualNorm_eq_toContinuousLinearMap_norm
  | exact _root_.dualNorm_eq_toContinuousLinearMap_norm (y := y)
  | solve | apply _root_.dualNorm_eq_toContinuousLinearMap_norm <;> assumption

#print axioms recovered_1

theorem recovered_2 (y : Module.Dual ℝ E) (x : E) :
    |y x| ≤ dualNorm y * ‖x‖ := by
  first
  | exact _root_.abs_apply_le_dual_norm_mul_norm
  | exact _root_.abs_apply_le_dual_norm_mul_norm (y := y) (x := x)
  | solve | apply _root_.abs_apply_le_dual_norm_mul_norm <;> assumption

#print axioms recovered_2
end


end


end Recovery_F_73b5ae516059abf12df12c7e

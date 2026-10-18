import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_7
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1f199d4e2acc0d6b709e5a77



-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [Nontrivial E]

-- Proof sketch: use the chapter owner declaration `dualNorm` and the earlier attainment theorem on
-- the closed unit ball. If `dualNorm y = 0`, every value on the unit sphere is `0`. Otherwise, a
-- maximizer on the closed unit ball must already lie on the unit sphere, since the dual-pairing
-- inequality would force strict inequality whenever `‖x‖ < 1`.
/-  Proposition 1.7: the dual norm of `y ∈ E*` can be computed by maximizing the canonical pairing
over the unit sphere, not just over the closed unit ball. Equivalently, `‖y‖_*` is the greatest
value of `y x` for `x` on `Metric.sphere (0 : E) 1`. -/

theorem recovered_0 (y : Module.Dual ℝ E) :
    IsGreatest (y '' Metric.sphere (0 : E) 1) (dualNorm y) := by
  first
  | exact _root_.dualNorm_isGreatest_on_unit_sphere
  | exact _root_.dualNorm_isGreatest_on_unit_sphere (y := y)
  | solve | apply _root_.dualNorm_isGreatest_on_unit_sphere <;> assumption

#print axioms recovered_0
end



end Recovery_F_1f199d4e2acc0d6b709e5a77

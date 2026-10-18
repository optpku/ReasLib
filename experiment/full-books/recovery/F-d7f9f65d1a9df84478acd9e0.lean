import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_d7f9f65d1a9df84478acd9e0





-- Declarations for this item will be appended below by the statement pipeline.

universe u

open Metric

/- Proposition 3.3 is a `bridge/view` specialization in the chapter convex-analysis API. The
owner declarations are `normal_cone`, Proposition 3.2's
`subdifferential_extended_indicator_eq_normal_cone`, and Chapter 1's canonical `dualNorm`
interface together with `exists_dualNorm_eq_apply`. The only primitive data here are the closed
unit ball and the point `x`; the dual-norm inequality description is derived API. -/

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Proof sketch: this is the closed-unit-ball specialization of the owner theorem
-- `subdifferential_extended_indicator_eq_normal_cone`.
/-  Proposition 3.3: the subdifferential of the indicator of the closed unit ball is its normal
cone. -/

theorem recovered_0 (x : E) :
    subdifferential (extendedIndicator (closedBall (0 : E) 1)) x =
      normal_cone (closedBall (0 : E) 1) x := by
  first
  | exact _root_.subdifferential_extended_indicator_closed_unit_ball_eq_normal_cone
  | exact _root_.subdifferential_extended_indicator_closed_unit_ball_eq_normal_cone (x := x)
  | solve | apply _root_.subdifferential_extended_indicator_closed_unit_ball_eq_normal_cone <;> assumption

#print axioms recovered_0
end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

-- Proof sketch: if `‖x‖ ≤ 1`, rewrite membership in `normal_cone (closedBall (0 : E) 1) x`
-- as `∀ z, ‖z‖ ≤ 1 → y z ≤ y x`, then use `exists_dualNorm_eq_apply` to realize the chapter owner
-- dual norm on the closed unit ball and `abs_apply_le_dual_norm_mul_norm` for the converse
-- bound. If `‖x‖ > 1`, then `x ∉ closedBall (0 : E) 1`, so the normal cone is empty by
-- definition.
/-  The normal cone of the closed unit ball is described by the chapter dual-norm inequality
`dualNorm y ≤ y x` on the ball and is empty outside the ball. -/

theorem recovered_1 (x : E) :
    normal_cone (closedBall (0 : E) 1) x =
      if ‖x‖ ≤ 1 then { y : Module.Dual ℝ E | dualNorm y ≤ y x } else ∅ := by
  first
  | exact _root_.normal_cone_closed_unit_ball_eq_if_dualNorm_le_apply
  | exact _root_.normal_cone_closed_unit_ball_eq_if_dualNorm_le_apply (x := x)
  | solve | apply _root_.normal_cone_closed_unit_ball_eq_if_dualNorm_le_apply <;> assumption

#print axioms recovered_1
end



end Recovery_F_d7f9f65d1a9df84478acd9e0

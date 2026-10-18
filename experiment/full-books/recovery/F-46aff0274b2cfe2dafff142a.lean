import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_9
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_46aff0274b2cfe2dafff142a






-- Declarations for this item will be appended below by the statement pipeline.

open Metric
open Matrix
open WithLp (toLp)

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

-- Proof sketch: maximize the continuous linear functional `y` on the compact closed unit ball.
-- The dual-pairing inequality gives the upper bound `support_function ≤ dualNorm`, while the
-- maximizing point gives the reverse inequality.
/-  Example 2.9 (1): the support function of the closed unit ball of a normed space is the dual
norm. -/

theorem recovered_0 (y : Module.Dual ℝ E) :
    support_function (closedBall (0 : E) 1) y = (dualNorm y : EReal) := by
  first
  | exact _root_.support_function_unit_ball_eq_dualNorm
  | exact _root_.support_function_unit_ball_eq_dualNorm (y := y)
  | solve | apply _root_.support_function_unit_ball_eq_dualNorm <;> assumption

#print axioms recovered_0
end

section

variable {n : ℕ} {p q : ENNReal}

-- Proof sketch: rewrite `support_function` by its defining `sSup` formula, identify the result
-- with the canonical `conjExponent` owner formula, and then rewrite the exponent using `hpq`.
/-  Example 2.9 (2): in `ℝ^n` with the `l_p` norm, the support function of the closed unit ball is
the conjugate `l_q` norm. -/

theorem recovered_1
    (hpq : ENNReal.HolderConjugate p q) (y : Fin n → ℝ) :
    support_function {x : Fin n → ℝ | ‖toLp p x‖ ≤ 1} (dotProductBilin ℝ ℝ y) =
      (‖toLp q y‖ : EReal) := by
  first
  | exact _root_.support_function_lp_unit_ball_eq_conjugate_lp_norm
  | exact _root_.support_function_lp_unit_ball_eq_conjugate_lp_norm (hpq := hpq) (y := y)
  | solve | apply _root_.support_function_lp_unit_ball_eq_conjugate_lp_norm <;> assumption

#print axioms recovered_1

theorem recovered_2
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (y : Fin n → ℝ) :
    support_function {x : Fin n → ℝ | Q.qNorm hQ x ≤ 1} (dotProductBilin ℝ ℝ y) =
      (Real.sqrt (dotProduct y (Q⁻¹.mulVec y)) : EReal) := by
  first
  | exact _root_.support_function_posDef_unit_ball_eq_sqrt_dotProduct_inv_mulVec
  | exact _root_.support_function_posDef_unit_ball_eq_sqrt_dotProduct_inv_mulVec (Q := Q) (hQ := hQ) (y := y)
  | solve | apply _root_.support_function_posDef_unit_ball_eq_sqrt_dotProduct_inv_mulVec <;> assumption

#print axioms recovered_2
end


end


end Recovery_F_46aff0274b2cfe2dafff142a

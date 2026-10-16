import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9db3b9839bc6b023b94b9c77



-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open Matrix WithLp
open scoped Matrix

section

variable {m n : ℕ}

/-  Proposition 1.1 (`source-facing`; `core/canonical` owner:
`ContinuousLinearMap.le_opNorm`; `bridge/view`: `Matrix.toLpLin`): for every real vector `x`, the
induced `(a,b)`-norm of a real matrix `A` bounds the `b`-norm of `A x` by
`‖A x‖_b ≤ ‖A‖_{a,b} ‖x‖_a`. In the project notation from Definition 1.34, this is the
source-facing `WithLp` coordinate form of the canonical operator-norm estimate defining
`‖A‖[a,b]`. -/

theorem recovered_0
    (a b : ENNReal) [Fact (1 ≤ a)] [Fact (1 ≤ b)]
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    ‖toLp b (A *ᵥ x)‖ ≤ ‖A‖[a,b] * ‖toLp a x‖ := by
  first
  | exact _root_.norm_mulVec_le_opNorm_toLpLin_mul_norm
  | exact _root_.norm_mulVec_le_opNorm_toLpLin_mul_norm (a := a) (b := b) (A := A) (x := x)
  | solve | apply _root_.norm_mulVec_le_opNorm_toLpLin_mul_norm <;> assumption

#print axioms recovered_0
end


end


end Recovery_F_9db3b9839bc6b023b94b9c77

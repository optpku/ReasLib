import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_34
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_380d384253b73f5f0c2dd8ff






-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open WithLp

namespace Matrix


open scoped Matrix

section

variable {m n : ℕ}
variable (a b : ENNReal) [Fact (1 ≤ a)] [Fact (1 ≤ b)]
variable (A : Matrix (Fin m) (Fin n) ℝ)

/- Definition 1.34 is recall-only: the induced `(a,b)`-norm of a real matrix is the canonical
operator norm `‖A‖[a,b]` of the continuous linear map associated to the owner object
`Matrix.toLpLin a b`. -/
#check (‖A‖[a,b] : ℝ)

-- Proof sketch: apply `ContinuousLinearMap.unit_le_opNorm` to the continuous linear map induced by
-- `A`, then rewrite its value on a coordinate vector using `Matrix.toLpLin_toLp`.
/-  Every vector in the closed unit ball of the `a`-norm is sent to a vector whose `b`-norm is
bounded by the induced matrix norm. -/

theorem recovered_0 {x : Fin n → ℝ} (hx : ‖toLp a x‖ ≤ 1) :
    ‖toLp b (A *ᵥ x)‖ ≤ ‖A‖[a,b] := by
  first
  | exact _root_.Matrix.norm_mulVec_le_opNorm_toLpLin
  | solve | apply _root_.Matrix.norm_mulVec_le_opNorm_toLpLin <;> assumption

#print axioms Matrix.recovered_0

theorem recovered_1 :
    ∃ x : Fin n → ℝ,
      ‖toLp a x‖ ≤ 1 ∧ ‖A‖[a,b] = ‖toLp b (A *ᵥ x)‖ := by
  first
  | exact _root_.Matrix.exists_norm_le_one_eq_opNorm_toLpLin
  | solve | apply _root_.Matrix.exists_norm_le_one_eq_opNorm_toLpLin <;> assumption

#print axioms Matrix.recovered_1
end

end Matrix


end


end Recovery_F_380d384253b73f5f0c2dd8ff

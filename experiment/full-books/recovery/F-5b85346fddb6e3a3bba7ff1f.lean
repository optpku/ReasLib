import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_17
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_5b85346fddb6e3a3bba7ff1f



-- Declarations for this item will be appended below by the statement pipeline.

open Matrix

noncomputable section

section

/- Definition 1.17: for a positive definite matrix `Q`, the `Q`-inner product on `ℝ^n` is
canonically given by the inner-product-space structure induced by `Matrix.toInnerProductSpace`;
its value on `x` and `y` is the matrix expression `xᵀ Q y`. -/
#check Matrix.toInnerProductSpace

variable {n : ℕ}

namespace Matrix

/-  The source-facing `Q`-inner product on `ℝ^n` induced by the canonical owner
`Matrix.toInnerProductSpace`. -/

abbrev recovered_0 (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (x y : Fin n → ℝ) : ℝ :=
  letI := Q.toInnerProductSpace hQ.posSemidef
  inner ℝ x y


example : @Matrix.recovered_0 = @_root_.Matrix.qInner := rfl
#print axioms Matrix.recovered_0
end Matrix

-- Proof sketch: unfold `Matrix.toInnerProductSpace`; over `ℝ`, the induced inner product is the
-- matrix expression `xᵀ Q y`, which is `dotProduct x (Q.mulVec y)` on `Fin n → ℝ`.
/-  For a positive definite real matrix, the induced inner product is the matrix formula
`xᵀ Q y`. -/

theorem recovered_1 (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) (x y : Fin n → ℝ) :
    letI := Q.toInnerProductSpace hQ.posSemidef
    inner ℝ x y = dotProduct x (Q.mulVec y) := by
  first
  | exact _root_.Matrix.inner_eq_dotProduct_mulVec_of_posDef
  | solve | apply _root_.Matrix.inner_eq_dotProduct_mulVec_of_posDef <;> assumption

#print axioms recovered_1

theorem recovered_2 (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) (x y : Fin n → ℝ) :
    Q.qInner hQ x y = dotProduct x (Q.mulVec y) := by
  first
  | exact _root_.qInner_eq_dotProduct_mulVec_of_posDef
  | solve | apply _root_.qInner_eq_dotProduct_mulVec_of_posDef <;> assumption

#print axioms recovered_2
end


end


end Recovery_F_5b85346fddb6e3a3bba7ff1f

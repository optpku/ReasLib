module
public import Mathlib.Analysis.Matrix.PosDef



public import ReasLib.Analysis.Matrix.PosDef



public import ReasLib.LinearAlgebra.Matrix.PosDef

@[expose] public section

open Matrix

noncomputable section

section

/- Definition 1.17: for a positive definite matrix `Q`, the `Q`-inner product on `ℝ^n` is
canonically given by the inner-product-space structure induced by `Matrix.toInnerProductSpace`;
its value on `x` and `y` is the matrix expression `xᵀ Q y`. -/
#check Matrix.toInnerProductSpace

variable {n : ℕ}

namespace Matrix

/-- The source-facing `Q`-inner product on `ℝ^n` induced by the canonical owner
`Matrix.toInnerProductSpace`. -/
abbrev qInner (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (x y : Fin n → ℝ) : ℝ :=
  letI := Q.toInnerProductSpace hQ.posSemidef
  inner ℝ x y

end Matrix

/- Definition 1.17: for a positive definite matrix `Q`, the induced inner product is the matrix
expression `xᵀ Q y`. -/
#check (Matrix.inner_eq_dotProduct_mulVec_of_posDef :
    ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (x y : Fin n → ℝ),
      letI := Q.toInnerProductSpace hQ.posSemidef
      inner ℝ x y = dotProduct x (Q.mulVec y))

-- Proof sketch: this is `inner_eq_dotProduct_mulVec_of_posDef` rewritten on the source-facing
-- owner `Matrix.qInner`.
/-- The source-facing `Q`-inner product agrees with the matrix formula `xᵀ Q y`. -/
theorem qInner_eq_dotProduct_mulVec_of_posDef (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) (x y : Fin n → ℝ) :
    Q.qInner hQ x y = dotProduct x (Q.mulVec y) := by
  simpa [Matrix.qInner] using inner_eq_dotProduct_mulVec_of_posDef Q hQ x y

end

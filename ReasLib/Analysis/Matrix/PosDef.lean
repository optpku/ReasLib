module

public import Mathlib.Analysis.Matrix.PosDef

/-!
# Positive definite real matrices

The inner product induced by a positive definite real matrix, expressed as the
matrix product `xᵀ Q y`.
-/

open Matrix

noncomputable section

variable {n : ℕ}

namespace Matrix

/-- For a positive definite real matrix, the inner product induced by
`Matrix.toInnerProductSpace` agrees with the matrix expression `xᵀ Q y`. -/
public theorem inner_eq_dotProduct_mulVec_of_posDef (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) (x y : Fin n → ℝ) :
    @Inner.inner ℝ (Fin n → ℝ) (Q.toInnerProductSpace hQ.posSemidef).toInner x y =
      dotProduct x (Q.mulVec y) := by
  change dotProduct (Q.mulVec y) x = dotProduct x (Q.mulVec y)
  simp [dotProduct_comm]

end Matrix

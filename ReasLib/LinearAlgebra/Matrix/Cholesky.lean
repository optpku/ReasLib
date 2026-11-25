module

public import Mathlib.LinearAlgebra.Matrix.Invertible

namespace Matrix

/-- For a supplied factorization `A = L * Lᵀ` with `L` invertible, applying the inverse of `L`
to `b` and then the inverse of `Lᵀ` gives a solution of the linear system with matrix `A`
and right-hand side `b`. -/
public theorem mulVec_cholesky_solve
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (A L : Matrix ι ι R) (b : ι → R) (hfactor : A = L * Lᵀ) (hL : Invertible L) :
    A *ᵥ ((@Matrix.invertibleTranspose _ _ _ _ _ L hL).invOf *ᵥ (hL.invOf *ᵥ b)) = b := by
  let hLt := @Matrix.invertibleTranspose _ _ _ _ _ L hL
  change A *ᵥ (hLt.invOf *ᵥ (hL.invOf *ᵥ b)) = b
  rw [hfactor, ← mulVec_mulVec (hLt.invOf *ᵥ (hL.invOf *ᵥ b)) L Lᵀ,
    mulVec_mulVec (hL.invOf *ᵥ b) Lᵀ hLt.invOf, hLt.mul_invOf_self, one_mulVec,
    mulVec_mulVec b L hL.invOf, hL.mul_invOf_self, one_mulVec]

end Matrix

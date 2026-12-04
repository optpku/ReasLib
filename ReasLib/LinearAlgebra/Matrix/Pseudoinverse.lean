/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Real.Basic

/-!
# Moore–Penrose inverses of real matrices

`Matrix.IsMoorePenroseInverse A B` states the two reflexive inverse identities
and the symmetry of both products `A * B` and `B * A`. These identities imply
`Aᵀ * A * B = Aᵀ` and show that `B * A` fixes vectors in the range of `Aᵀ`.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 10.
-/

@[expose] public section

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A real matrix `B` is a Moore–Penrose inverse of `A` if the two reflexive inverse identities
`A * B * A = A` and `B * A * B = B` hold and both products `A * B` and `B * A` are symmetric. -/
abbrev IsMoorePenroseInverse (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ) : Prop :=
  A * B * A = A ∧
    B * A * B = B ∧
    (A * B).transpose = A * B ∧
    (B * A).transpose = B * A

/-- The Moore–Penrose inverse relation is equivalent to the two reflexive inverse identities
together with transpose symmetry of both products. -/
theorem isMoorePenroseInverse_iff (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ) :
    IsMoorePenroseInverse A B ↔
      A * B * A = A ∧
        B * A * B = B ∧
        (A * B).transpose = A * B ∧
        (B * A).transpose = B * A :=
  Iff.rfl

namespace IsMoorePenroseInverse

/-- The Penrose identities imply
`Aᵀ * A * B = Aᵀ`. -/
theorem transpose_mul_mul_eq
    {A : Matrix ι κ ℝ} {B : Matrix κ ι ℝ}
    (h : IsMoorePenroseInverse A B) :
    A.transpose * A * B = A.transpose := by
  rcases h with ⟨hleft, _, hsymLeft, _⟩
  have hsym : B.transpose * A.transpose = A * B := by
    simpa [Matrix.transpose_mul] using hsymLeft
  apply Matrix.transpose_injective
  -- Transpose the target identity and collapse it with `A * B * A = A`.
  calc
    ((A.transpose * A * B).transpose)
        = (B.transpose * A.transpose) * A := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (A * B) * A := by
          rw [hsym]
    _ = A := hleft
    _ = (A.transpose).transpose := by simp

/-- The row projector `B * A` fixes the
row space of `A`, so it fixes vectors of the form `Aᵀ d`. -/
theorem rowProjector_mul_transpose_eq
    {A : Matrix ι κ ℝ} {B : Matrix κ ι ℝ}
    (h : IsMoorePenroseInverse A B) :
    B * A * A.transpose = A.transpose := by
  rcases h with ⟨hleft, _, _, hsymRight⟩
  have hsym : A.transpose * B.transpose = B * A := by
    simpa [Matrix.transpose_mul] using hsymRight
  apply Matrix.transpose_injective
  -- Again, transpose the target identity and reduce to `A * B * A = A`.
  calc
    ((B * A * A.transpose).transpose)
        = A * A.transpose * B.transpose := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = A * (B * A) := by rw [Matrix.mul_assoc, hsym]
    _ = A * B * A := by rw [Matrix.mul_assoc]
    _ = A := hleft
    _ = (A.transpose).transpose := by simp

end IsMoorePenroseInverse

end Matrix

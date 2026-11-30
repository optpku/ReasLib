module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

public section

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A rectangular real matrix `B` is a Moore–Penrose pseudoinverse of `A` when
`A * B * A = A` and `B * A * B = B`, and both products `A * B` and `B * A`
are symmetric. -/
@[expose] def IsMoorePenroseInverse (B : Matrix κ ι ℝ) (A : Matrix ι κ ℝ) : Prop :=
  A * B * A = A ∧
    B * A * B = B ∧
    (A * B).transpose = A * B ∧
    (B * A).transpose = B * A

/-- For rectangular real matrices, `B` is a Moore–Penrose pseudoinverse of `A`
if and only if the four Penrose identities hold. -/
theorem isMoorePenroseInverse_iff (B : Matrix κ ι ℝ) (A : Matrix ι κ ℝ) :
    IsMoorePenroseInverse B A ↔
      A * B * A = A ∧
        B * A * B = B ∧
        (A * B).transpose = A * B ∧
        (B * A).transpose = B * A :=
  Iff.rfl

end Matrix

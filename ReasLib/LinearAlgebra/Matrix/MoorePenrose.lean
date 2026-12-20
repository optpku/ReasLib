/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

/-!
# Moore–Penrose pseudoinverses

For a rectangular real matrix `A`, `Matrix.IsMoorePenroseInverse B A` states that
`A * B * A = A` and `B * A * B = B`, with both `A * B` and `B * A`
symmetric. `Matrix.isMoorePenroseInverse_iff` exposes the four identities for use
in either direction.
-/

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

/-- The Penrose identities are invariant under exchanging the matrix with its pseudoinverse. -/
theorem isMoorePenroseInverse_comm (B : Matrix κ ι ℝ) (A : Matrix ι κ ℝ) :
    IsMoorePenroseInverse B A ↔ IsMoorePenroseInverse A B := by
  rw [isMoorePenroseInverse_iff B A, isMoorePenroseInverse_iff A B]
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;> exact ⟨h₂, h₁, h₄, h₃⟩

end Matrix

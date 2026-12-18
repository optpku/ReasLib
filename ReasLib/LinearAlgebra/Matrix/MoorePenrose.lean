/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.LinearAlgebra.Matrix.Pseudoinverse

/-!
# Symmetry of the Moore–Penrose inverse relation

The matrix library writes `Matrix.IsMoorePenroseInverse A B` for a
pseudoinverse `B` of `A`. Algorithms which supply the inverse first can
use `Matrix.isMoorePenroseInverse_iff_inverse_first`. It lists the four
identities in the same order as the formulation with `A` first.
-/

public section

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Interchanging the matrices permutes the Penrose equations in pairs. -/
theorem IsMoorePenroseInverse.symm {A : Matrix ι κ ℝ} {B : Matrix κ ι ℝ}
    (h : IsMoorePenroseInverse A B) : IsMoorePenroseInverse B A :=
  ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

theorem isMoorePenroseInverse_comm (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ) :
    IsMoorePenroseInverse A B ↔ IsMoorePenroseInverse B A :=
  ⟨IsMoorePenroseInverse.symm,IsMoorePenroseInverse.symm⟩

/-- The inverse-first statement, with the equations for `A` preceding
those for `B`. -/
theorem isMoorePenroseInverse_iff_inverse_first (B : Matrix κ ι ℝ) (A : Matrix ι κ ℝ) :
    IsMoorePenroseInverse B A ↔
      A * B * A = A ∧
        B * A * B = B ∧
        (A * B).transpose = A * B ∧
        (B * A).transpose = B * A :=
  (isMoorePenroseInverse_comm B A).trans (isMoorePenroseInverse_iff A B)

end Matrix

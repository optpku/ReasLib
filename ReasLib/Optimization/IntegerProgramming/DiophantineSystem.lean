/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Defs

/-!
# Integer solutions of matrix equations

For a finite integer matrix `A` and integer right-hand side `b`,
`IntegerLinearSystem.solutionSet` collects the integer vectors `x`
satisfying `A *ᵥ x = b`. The membership lemma exposes this equation
directly.
-/

@[expose] public section

open scoped Matrix

namespace IntegerLinearSystem

/-- The set of integer vectors solving a finite matrix equation `A *ᵥ x = b`. -/
def solutionSet {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) : Set (Fin n → ℤ) :=
  {x | A *ᵥ x = b}

/-- Membership in the integer matrix-equation solution set is exactly its defining equation. -/
theorem mem_solutionSet_iff {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (x : Fin n → ℤ) : x ∈ solutionSet A b ↔ A *ᵥ x = b := Iff.rfl

end IntegerLinearSystem

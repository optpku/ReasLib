/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

/-!
# Matrix signings

A signing chooses independently for each entry whether to keep it or
negate it. Every signing arises from a Boolean matrix encoding these
choices. Over a commutative ring, a matrix admits a totally unimodular
signing exactly when some Boolean choice of signs produces a matrix
whose square minors have determinants in `{0, 1, -1}`.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

section Signing

variable {m n α : Type*} [Neg α]

/-- Given a Boolean matrix and a coefficient matrix, negate exactly the entries selected by the Boolean matrix. -/
def signed (ε : Matrix m n Bool) (A : Matrix m n α) : Matrix m n α :=
  fun i j ↦ if ε i j then -(A i j) else A i j

/-- Entrywise computation rule for the Boolean signing of a matrix. -/
theorem signed_apply (ε : Matrix m n Bool) (A : Matrix m n α) (i : m) (j : n) :
    ε.signed A i j = if ε i j then -(A i j) else A i j :=
  rfl

/-- A matrix is a signing of another when each entry is either unchanged or negated. -/
def IsSigningOf (S A : Matrix m n α) : Prop :=
  ∀ i j, S i j = A i j ∨ S i j = -(A i j)

/-- Entrywise characterization of the matrix signing predicate. -/
theorem isSigningOf_iff {S A : Matrix m n α} :
    S.IsSigningOf A ↔ ∀ i j, S i j = A i j ∨ S i j = -(A i j) :=
  Iff.rfl

/-- A matrix signing is equivalent to choosing a Boolean sign pattern entrywise. -/
theorem isSigningOf_iff_exists_signed {S A : Matrix m n α} :
    S.IsSigningOf A ↔ ∃ ε : Matrix m n Bool, ε.signed A = S := by
  classical
  constructor
  · intro h
    refine ⟨fun i j ↦ S i j ≠ A i j, ?_⟩
    ext i j
    by_cases hij : S i j = A i j
    · simp [signed, hij]
    · rcases h i j with hij' | hij'
      · exact (hij hij').elim
      · simpa [signed, hij] using hij'.symm
  · rintro ⟨ε, rfl⟩ i j
    by_cases hij : ε i j
    · simp [signed, hij]
    · simp [signed, hij]

end Signing

section TotallyUnimodularSigning

variable {m n R : Type*} [CommRing R]

/-- A matrix has a totally unimodular signing when one of its signings is totally unimodular. -/
def HasTotallyUnimodularSigning (A : Matrix m n R) : Prop :=
  ∃ S : Matrix m n R, S.IsSigningOf A ∧ S.IsTotallyUnimodular

/-- A totally unimodular signing exists exactly when a Boolean sign pattern produces one. -/
theorem hasTotallyUnimodularSigning_iff (A : Matrix m n R) :
    A.HasTotallyUnimodularSigning ↔
      ∃ ε : Matrix m n Bool, (ε.signed A).IsTotallyUnimodular := by
  constructor
  · rintro ⟨S, hS, hTU⟩
    rcases (isSigningOf_iff_exists_signed).1 hS with ⟨ε, rfl⟩
    exact ⟨ε, hTU⟩
  · rintro ⟨ε, hTU⟩
    exact ⟨ε.signed A, (isSigningOf_iff_exists_signed).2 ⟨ε, rfl⟩, hTU⟩

end TotallyUnimodularSigning

end Matrix

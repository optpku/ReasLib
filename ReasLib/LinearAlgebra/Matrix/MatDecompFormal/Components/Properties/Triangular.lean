/-
Copyright (c) 2026 Wanli Ma, Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Wanli Ma, Zichen Wang
Source: https://github.com/wl-ma/MatDecompFormal
-/
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Order.Sum.Order
import ReasLib.LinearAlgebra.Matrix.BlockTriangular

/-!
# Triangular Matrix Properties

This file defines the properties of upper triangular, lower triangular, and
unit lower triangular matrices.

Design notes:

* The definitions require only `LT` on the index type.
* `IsUpperTriangular` uses `Matrix.BlockTriangular` with the identity map as the blocking function
  `fun i ↦ i`, so the condition is equivalent to: if `j < i`, then `A i j = 0`.
-/

namespace MatDecompFormal.Components.Properties

open Matrix

section Triangular

variable {ι R : Type*} [Zero R]

/--
`IsUpperTriangular A`: matrix `A` is upper triangular under the given index order.

Formally, it is defined as `BlockTriangular` with respect to the identity map `id : ι → ι`:
if `j < i`, then `A i j = 0`.
-/
def IsUpperTriangular [LT ι] (A : Matrix ι ι R) : Prop :=
  BlockTriangular A (fun i : ι => i)

/-- A block matrix on a lexicographic sum is upper triangular if and only if
both diagonal blocks are upper triangular and the lower-left block is zero. -/
lemma isUpperTriangular_fromBlocks_lex_iff
    {α β : Type*} [LT α] [LT β]
    (A : Matrix α α R) (B : Matrix α β R) (C : Matrix β α R) (D : Matrix β β R) :
    IsUpperTriangular (ι := α ⊕ₗ β) (fromBlocks A B C D) ↔
      IsUpperTriangular A ∧ IsUpperTriangular D ∧ C = 0 := by
  dsimp [IsUpperTriangular, BlockTriangular]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      exact h (i := Sum.inlₗ i) (j := Sum.inlₗ j) (Sum.Lex.inl_lt_inl_iff.mpr hij)
    · intro i j hij
      exact h (i := Sum.inrₗ i) (j := Sum.inrₗ j) (Sum.Lex.inr_lt_inr_iff.mpr hij)
    · ext i j
      exact h (i := Sum.inrₗ i) (j := Sum.inlₗ j) (Sum.Lex.inl_lt_inr j i)
  · rintro ⟨hA, hD, rfl⟩ i j hij
    rcases i with (i | i) <;> rcases j with (j | j)
    · exact hA (Sum.Lex.inl_lt_inl_iff.mp hij)
    · exact (Sum.Lex.not_inr_lt_inl hij).elim
    · rfl
    · exact hD (Sum.Lex.inr_lt_inr_iff.mp hij)

/--
`IsLowerTriangular A`: matrix `A` is lower triangular if and only if `Aᵀ` is upper triangular.
-/
def IsLowerTriangular [LT ι] (A : Matrix ι ι R) : Prop :=
  IsUpperTriangular Aᵀ

/--
`IsUnitLowerTriangular A`: `A` is a unit lower triangular matrix,
that is, lower triangular with all diagonal entries equal to `1`.
-/
def IsUnitLowerTriangular [LT ι] [One R] (A : Matrix ι ι R) : Prop :=
  IsLowerTriangular A ∧ A.diag = 1

/-! ### Basic Properties -/

variable [One R] [Preorder ι]

/-- The identity matrix `1` is upper triangular. -/
lemma isUpperTriangular_one [DecidableEq ι] : IsUpperTriangular (1 : Matrix ι ι R) := by
  -- The identity matrix is BlockTriangular for any blocking function.
  dsimp [IsUpperTriangular]
  simpa using
    (blockTriangular_one (b := fun i : ι => i))

/-- The identity matrix `1` is lower triangular. -/
lemma isLowerTriangular_one [DecidableEq ι] : IsLowerTriangular (1 : Matrix ι ι R) := by
  dsimp [IsLowerTriangular]
  -- `(1 : Matrix _ _ _)ᵀ = 1`
  simpa [Matrix.transpose_one] using
    isUpperTriangular_one

/-- The identity matrix `1` is unit lower triangular. -/
lemma isUnitLowerTriangular_one [DecidableEq ι] : IsUnitLowerTriangular (1 : Matrix ι ι R) := by
  constructor
  · exact isLowerTriangular_one
  · -- All diagonal entries are 1
    simp [Matrix.diag_one]

/-- Unit lower triangular matrices are lower triangular. -/
lemma isLowerTriangular_of_isUnitLowerTriangular
    {A : Matrix ι ι R} (hA : IsUnitLowerTriangular A) :
    IsLowerTriangular A :=
  hA.1

omit [One R] in
/-- A diagonal matrix is lower triangular. -/
lemma isLowerTriangular_diagonal [DecidableEq ι] (d : ι → R) :
    IsLowerTriangular (Matrix.diagonal d) := by
  exact (Matrix.blockTriangular_transpose_iff
    (α := ιᵒᵈ) (M := Matrix.diagonal d) (b := id)).mpr
    (Matrix.blockTriangular_diagonal (b := OrderDual.toDual) d)

/--
Any square matrix indexed by a subsingleton type, a type with at most one element, is upper
triangular because no index is strictly less than another.
-/
lemma isUpperTriangular_of_subsingleton {ι R} [Zero R] [Preorder ι] [Subsingleton ι]
    (A : Matrix ι ι R) : IsUpperTriangular A :=
  Matrix.BlockTriangular.of_subsingleton A id

/--
Any square matrix indexed by a subsingleton type is also lower triangular.
-/
lemma isLowerTriangular_of_subsingleton {ι R} [Zero R] [Preorder ι] [Subsingleton ι]
    (A : Matrix ι ι R) : IsLowerTriangular A := by
  -- Proof: A is lower triangular iff Aᵀ is upper triangular.
  -- Aᵀ is also indexed by a Subsingleton type, so it is upper triangular.
  dsimp [IsLowerTriangular]
  exact isUpperTriangular_of_subsingleton Aᵀ

end Triangular

section TriangularMultiplication

variable {ι R : Type*} [Fintype ι] [LinearOrder ι] [NonUnitalNonAssocSemiring R]

/-- The product of lower triangular matrices is lower triangular. -/
lemma isLowerTriangular_mul
    {A B : Matrix ι ι R} (hA : IsLowerTriangular A) (hB : IsLowerTriangular B) :
    IsLowerTriangular (A * B) := by
  have hA' := (Matrix.blockTriangular_transpose_iff
    (α := ιᵒᵈ) (M := A) (b := id)).mp hA
  have hB' := (Matrix.blockTriangular_transpose_iff
    (α := ιᵒᵈ) (M := B) (b := id)).mp hB
  exact (Matrix.blockTriangular_transpose_iff
    (α := ιᵒᵈ) (M := A * B) (b := id)).mpr (hA'.mul hB')

end TriangularMultiplication

end MatDecompFormal.Components.Properties

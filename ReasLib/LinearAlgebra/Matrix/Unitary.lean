/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Unitary matrices

The conjugate-transpose equations characterize unitary group membership.
Unitarity is preserved by multiplication, reindexing, and adjoining an identity block.
-/

public section

namespace MatDecompFormal.Instances

open Matrix

variable {ι : Type*}

/-- A square matrix is unitary when its conjugate transpose is both a left and a right inverse. -/
@[expose] def IsUnitaryMatrix {𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι 𝕜) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1

/-- The two unitary matrix equations characterize membership in the unitary group. -/
theorem isUnitaryMatrix_iff_mem_unitaryGroup
    {𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] (U : Matrix ι ι 𝕜) :
    IsUnitaryMatrix U ↔ U ∈ Matrix.unitaryGroup ι 𝕜 := by
  simpa only [IsUnitaryMatrix, Matrix.star_eq_conjTranspose] using
    (Unitary.mem_iff (U := U)).symm

/-- A unitary matrix is a unit of the matrix ring. -/
lemma isUnit_of_isUnitaryMatrix
    {n : Type*} [Fintype n] [DecidableEq n] {V : Matrix n n ℂ}
    (hV : IsUnitaryMatrix V) :
    IsUnit V :=
  Unitary.isUnit_coe
    (U := (⟨V, (isUnitaryMatrix_iff_mem_unitaryGroup V).1 hV⟩ : Matrix.unitaryGroup n ℂ))

/-- The identity matrix is unitary. -/
lemma isUnitaryMatrix_one {𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] :
    IsUnitaryMatrix (1 : Matrix ι ι 𝕜) :=
  (isUnitaryMatrix_iff_mem_unitaryGroup _).2 (Matrix.unitaryGroup ι 𝕜).one_mem

/-- The product of two unitary matrices is unitary. -/
lemma isUnitaryMatrix_mul {𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {U V : Matrix ι ι 𝕜}
    (hU : IsUnitaryMatrix U) (hV : IsUnitaryMatrix V) :
    IsUnitaryMatrix (U * V) :=
  (isUnitaryMatrix_iff_mem_unitaryGroup _).2 <|
    (Matrix.unitaryGroup ι 𝕜).mul_mem
      ((isUnitaryMatrix_iff_mem_unitaryGroup _).1 hU)
      ((isUnitaryMatrix_iff_mem_unitaryGroup _).1 hV)

/-- The conjugate transpose of a unitary complex matrix is unitary. -/
lemma isUnitaryMatrix_conjTranspose
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : IsUnitaryMatrix Q) :
    IsUnitaryMatrix Qᴴ := by
  constructor
  · simpa using hQ.2
  · simpa using hQ.1

/-- Simultaneously reindexing the rows and columns preserves unitarity. -/
lemma isUnitaryMatrix_reindex
    {𝕜 : Type*} [RCLike 𝕜]
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {U : Matrix α α 𝕜} (hU : IsUnitaryMatrix U) :
    IsUnitaryMatrix (Matrix.reindex e e U) := by
  constructor
  · have h := congrArg (Matrix.reindex e e) hU.1
    simpa [IsUnitaryMatrix, Matrix.conjTranspose_reindex, Matrix.submatrix_mul_equiv] using h
  · have h := congrArg (Matrix.reindex e e) hU.2
    simpa [IsUnitaryMatrix, Matrix.conjTranspose_reindex, Matrix.submatrix_mul_equiv] using h

section BlockLift

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- Adjoining a one-dimensional identity block preserves unitarity. -/
lemma isUnitaryMatrix_blockDiag_one
    {𝕜 : Type*} [RCLike 𝕜]
    {U : Matrix β β 𝕜} (hU : IsUnitaryMatrix U) :
    IsUnitaryMatrix
      (fromBlocks (1 : Matrix Unit Unit 𝕜) 0 0 U :
        Matrix (Unit ⊕ β) (Unit ⊕ β) 𝕜) := by
  constructor
  · calc
      (fromBlocks (1 : Matrix Unit Unit 𝕜) 0 0 U :
          Matrix (Unit ⊕ β) (Unit ⊕ β) 𝕜)ᴴ *
          (fromBlocks (1 : Matrix Unit Unit 𝕜) 0 0 U :
            Matrix (Unit ⊕ β) (Unit ⊕ β) 𝕜)
          = fromBlocks (1 : Matrix Unit Unit 𝕜) 0 0 (Uᴴ * U) := by
        simp [Matrix.fromBlocks_conjTranspose, fromBlocks_multiply]
      _ = 1 := by
        rw [hU.1]
        exact Matrix.fromBlocks_one
  · calc
      (fromBlocks (1 : Matrix Unit Unit 𝕜) 0 0 U :
          Matrix (Unit ⊕ β) (Unit ⊕ β) 𝕜) *
          (fromBlocks (1 : Matrix Unit Unit 𝕜) 0 0 U :
            Matrix (Unit ⊕ β) (Unit ⊕ β) 𝕜)ᴴ
          = fromBlocks (1 : Matrix Unit Unit 𝕜) 0 0 (U * Uᴴ) := by
        simp [Matrix.fromBlocks_conjTranspose, fromBlocks_multiply]
      _ = 1 := by
        rw [hU.2]
        exact Matrix.fromBlocks_one

end BlockLift

end MatDecompFormal.Instances

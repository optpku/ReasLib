/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring

/-!
# The Desnanot–Jacobi determinant identity

For a block matrix with an invertible leading block and a two-by-two trailing block,
`Matrix.det_fromBlocks_jacobi` expresses the product of the full and leading
determinants as the difference of two products of bordered determinants. Each
bordered matrix retains the leading block and one additional row and column.
The proof applies the Schur complement formula to all five bordered or full
determinants and expands the resulting two-by-two determinant.
-/

@[expose] public section

namespace Matrix

/-- The single column `k` of a two-column block, viewed as a one-column block. -/
def singleColumnBlock {R : Type*} {m : Type*} (B : Matrix m (Fin 2) R) (k : Fin 2) :
    Matrix m (Fin 1) R := fun a _ ↦ B a k

/-- The single row `k` of a two-row block, viewed as a one-row block. -/
def singleRowBlock {R : Type*} {m : Type*} (C : Matrix (Fin 2) m R) (k : Fin 2) :
    Matrix (Fin 1) m R := fun _ a ↦ C k a

/-- The `(k, l)` entry of a `2 × 2` block, viewed as a `1 × 1` block. -/
def singleEntryBlock {R : Type*} (D : Matrix (Fin 2) (Fin 2) R) (k l : Fin 2) :
    Matrix (Fin 1) (Fin 1) R := fun _ _ ↦ D k l

/-- The `1 × 1` Schur complement of a corner entry is the corresponding entry of the full
Schur complement. -/
private lemma singleEntryBlock_sub_mul_invOf {R : Type*} [CommRing R] {m : Type*} [Fintype m]
    [DecidableEq m] (A : Matrix m m R) (B : Matrix m (Fin 2) R) (C : Matrix (Fin 2) m R)
    (D : Matrix (Fin 2) (Fin 2) R) (k l : Fin 2) [Invertible A] :
    (singleEntryBlock D k l - singleRowBlock C k * ⅟A * singleColumnBlock B l) 0 0 =
      (D - C * ⅟A * B) k l := by
  simp only [Matrix.sub_apply, singleEntryBlock, singleRowBlock, singleColumnBlock,
    Matrix.mul_apply]

/-- Desnanot–Jacobi determinant identity for a matrix displayed as a two-by-two block
matrix with invertible leading block: the determinant of the full matrix times the
determinant of its leading block equals the product of the two one-step cofactors minus the
product of the two corner cofactors. -/
theorem det_fromBlocks_jacobi {R : Type*} [CommRing R] {m : Type*} [Fintype m]
    [DecidableEq m] (A : Matrix m m R) (B : Matrix m (Fin 2) R) (C : Matrix (Fin 2) m R)
    (D : Matrix (Fin 2) (Fin 2) R) [invA : Invertible A] :
    (Matrix.fromBlocks A B C D).det * A.det =
      (Matrix.fromBlocks A (singleColumnBlock B 1) (singleRowBlock C 1)
          (singleEntryBlock D 1 1)).det *
        (Matrix.fromBlocks A (singleColumnBlock B 0) (singleRowBlock C 0)
          (singleEntryBlock D 0 0)).det -
      (Matrix.fromBlocks A (singleColumnBlock B 0) (singleRowBlock C 1)
          (singleEntryBlock D 1 0)).det *
        (Matrix.fromBlocks A (singleColumnBlock B 1) (singleRowBlock C 0)
          (singleEntryBlock D 0 1)).det := by
  -- Expand all five block determinants through the Schur complement of the leading block.
  rw [Matrix.det_fromBlocks₁₁ A B C D,
    Matrix.det_fromBlocks₁₁ A (singleColumnBlock B 1) (singleRowBlock C 1)
      (singleEntryBlock D 1 1),
    Matrix.det_fromBlocks₁₁ A (singleColumnBlock B 0) (singleRowBlock C 0)
      (singleEntryBlock D 0 0),
    Matrix.det_fromBlocks₁₁ A (singleColumnBlock B 0) (singleRowBlock C 1)
      (singleEntryBlock D 1 0),
    Matrix.det_fromBlocks₁₁ A (singleColumnBlock B 1) (singleRowBlock C 0)
      (singleEntryBlock D 0 1)]
  -- Both sides are now polynomials in the four entries of the Schur complement.
  rw [Matrix.det_fin_two, Matrix.det_fin_one, Matrix.det_fin_one, Matrix.det_fin_one,
    Matrix.det_fin_one]
  rw [← singleEntryBlock_sub_mul_invOf A B C D 0 0, ← singleEntryBlock_sub_mul_invOf A B C D 1 1,
    ← singleEntryBlock_sub_mul_invOf A B C D 0 1, ← singleEntryBlock_sub_mul_invOf A B C D 1 0]
  ring

end Matrix

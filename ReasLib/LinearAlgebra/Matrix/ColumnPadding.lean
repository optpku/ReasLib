/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/

module

public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Zero-column padding

Appending a zero block on the right commutes with left multiplication.
Multiplication by the rectangular matrix `[I 0]` gives the same padding.
-/

@[expose] public section

universe u v

namespace Matrix

variable {R : Type v} {m n κ : Type u} [CommSemiring R]

/-- Append a zero column block to the right of a rectangular matrix. -/
def appendZeroCols (A : Matrix m n R) : Matrix m (n ⊕ κ) R :=
  fromCols A 0

/-- The rectangular projection matrix `[I 0]` has the identity on its left column block. -/
def leftProjection [DecidableEq n] : Matrix n (n ⊕ κ) R :=
  appendZeroCols 1

/-- The left block of a zero-padded matrix retains the original entries. -/
@[simp] lemma appendZeroCols_apply_inl (A : Matrix m n R) (i : m) (j : n) :
    appendZeroCols (κ := κ) A i (Sum.inl j) = A i j :=
  fromCols_apply_inl A 0 i j

/-- Every entry in the right block of a zero-padded matrix is zero. -/
@[simp] lemma appendZeroCols_apply_inr (A : Matrix m n R) (i : m) (j : κ) :
    appendZeroCols A i (Sum.inr j) = 0 :=
  fromCols_apply_inr A 0 i j

/-- Left multiplication commutes with appending zero columns. -/
lemma mul_appendZeroCols {ℓ : Type u} [Fintype ℓ] [Fintype m]
    (P : Matrix ℓ m R) (A : Matrix m n R) :
    P * appendZeroCols (κ := κ) A = appendZeroCols (κ := κ) (P * A) := by
  simp [appendZeroCols, mul_fromCols]

/-- Multiplying a padded matrix by `diag(Q, I)` pads the product with `Q`. -/
lemma appendZeroCols_mul_blockDiag_right [Fintype n] [Fintype κ] [DecidableEq κ]
    (A : Matrix m n R) (Q : Matrix n n R) :
    appendZeroCols (κ := κ) A *
        (fromBlocks Q 0 0 (1 : Matrix κ κ R) : Matrix (n ⊕ κ) (n ⊕ κ) R) =
      appendZeroCols (κ := κ) (A * Q) := by
  simp [appendZeroCols, fromCols_mul_fromBlocks]

/-- Right multiplication by `[I 0]` appends zero columns. -/
lemma mul_leftProjection [Fintype n] [DecidableEq n] (A : Matrix m n R) :
    A * leftProjection (κ := κ) = appendZeroCols (κ := κ) A := by
  simp [leftProjection, appendZeroCols, mul_fromCols]

end Matrix

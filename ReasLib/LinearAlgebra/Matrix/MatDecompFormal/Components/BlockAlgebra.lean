/-
Copyright (c) 2026 Wanli Ma, Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Wanli Ma, Zichen Wang
Source: https://github.com/wl-ma/MatDecompFormal
-/
import Mathlib.Data.Matrix.Block

/-!
# Block Algebra

This file collects normalized two-by-two block matrix products over a semiring.
The formulas describe how diagonal and triangular factors act on the blocks.
-/

namespace MatDecompFormal.Components

open Matrix

section BlockAlgebra

variable {ι₁ ι₂ κ₁ κ₂ : Type*} {R : Type*} [Semiring R]

/-- A left factor with identity upper-left block and zero off-diagonal blocks
preserves the upper block row and left-multiplies each lower block by `P'`. -/
lemma block_P_mul_A
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    [DecidableEq ι₁]
    (A₁₁ : Matrix ι₁ κ₁ R) (A₁₂ : Matrix ι₁ κ₂ R)
    (A₂₁ : Matrix ι₂ κ₁ R) (A₂₂ : Matrix ι₂ κ₂ R)
    (P' : Matrix ι₂ ι₂ R) :
    (fromBlocks (1 : Matrix ι₁ ι₁ R) 0 0 P') *
        (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) =
      fromBlocks A₁₁ A₁₂ (P' * A₂₁) (P' * A₂₂) := by
  simp [fromBlocks_multiply]

/-- Multiplying a left factor with identity upper-left block and zero upper-right block
by a right factor with zero lower-left block preserves the right factor's upper block row.
The lower blocks of the product are `L₂₁ * U₁₁` and `L₂₁ * U₁₂ + L' * U'`. -/
lemma block_L_mul_U
    [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁]
    (L₂₁ : Matrix ι₂ ι₁ R) (L' : Matrix ι₂ ι₂ R)
    (U₁₁ : Matrix ι₁ ι₁ R) (U₁₂ : Matrix ι₁ ι₂ R)
    (U' : Matrix ι₂ ι₂ R) :
    (fromBlocks (1 : Matrix ι₁ ι₁ R) 0 L₂₁ L') *
        (fromBlocks U₁₁ U₁₂ (0 : Matrix ι₂ ι₁ R) U') =
      fromBlocks U₁₁ U₁₂ (L₂₁ * U₁₁) (L₂₁ * U₁₂ + L' * U') := by
  simp [fromBlocks_multiply]

/-- A left factor with identity upper-left block and zero off-diagonal blocks preserves
the zero first block column and upper-right block of the right factor. The lower-right
block of the product is `L' * U'`. -/
lemma block_diag_L_mul_block_U
    [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁]
    (L' : Matrix ι₂ ι₂ R)
    (U₁₂ : Matrix ι₁ ι₂ R)
    (U' : Matrix ι₂ ι₂ R) :
    (fromBlocks (1 : Matrix ι₁ ι₁ R) 0
                (0 : Matrix ι₂ ι₁ R) L') *
        (fromBlocks (0 : Matrix ι₁ ι₁ R) U₁₂
                    (0 : Matrix ι₂ ι₁ R) U') =
      fromBlocks (0 : Matrix ι₁ ι₁ R) U₁₂
                 (0 : Matrix ι₂ ι₁ R) (L' * U') := by
  simp [fromBlocks_multiply]

end BlockAlgebra

end MatDecompFormal.Components

/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Abstractions.ReductionMethod
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.Reindex
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Schur reduction at the least index

LU, PLU and LDL use the same algebraic operation. Reconstructing the original
matrix only needs additive cancellation. The eligibility of a pivot and the
factorization of the resulting slice are specific to each driver.
-/

namespace MatDecompFormal.Framework

open MatDecompFormal.Abstractions Matrix

variable {R : Type*}

/-- Multiply the lower-left block of the head-tail split of `A` on the right
by the one-entry matrix of the supplied scalar inverse of the head pivot. -/
noncomputable def headLowerFactor
    (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] [Semiring R] [Inv R]
    (A : Matrix ι ι R) : Matrix (TailIdx ι) Unit R :=
  let A' := headTailMatrix ι A
  A'.toBlocks₂₁ * headPivotInv ι A

/-- The tail Schur slice of `A` is its lower-right block minus
`(A₂₁ * H) * A₁₂`, where `H` is the one-entry matrix formed with the supplied
scalar inverse operation on the head pivot. -/
noncomputable def headSchurSlice
    (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] [Ring R] [Inv R]
    (A : Matrix ι ι R) : Matrix (TailIdx ι) (TailIdx ι) R :=
  let A' := headTailMatrix ι A
  A'.toBlocks₂₂ - headLowerFactor ι A * A'.toBlocks₁₂

/-- Form the Schur slice whenever the driver accepts the current matrix. -/
noncomputable def headSchurReductionWith
    (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] [Ring R] [Inv R]
    (eligible : Matrix ι ι R → Prop) :
    ReductionMethod ι ι (TailIdx ι) (TailIdx ι) R where
  IsSliceable := eligible
  slice := fun A _ => headSchurSlice ι A
  reconstruct := fun A _ S =>
    let B := headTailMatrix ι A
    let D := S + headLowerFactor ι A * B.toBlocks₁₂
    (fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ D).reindex
      (headTailEquiv (α := ι)).symm (headTailEquiv (α := ι)).symm
  reconstruct_slice_eq := by
    intro A _
    let B := headTailMatrix ι A
    let C := headLowerFactor ι A * B.toBlocks₁₂
    change (fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁
      (B.toBlocks₂₂ - C + C)).reindex (headTailEquiv (α := ι)).symm
        (headTailEquiv (α := ι)).symm = A
    rw [sub_add_cancel, fromBlocks_toBlocks]
    exact reindex_symm_eq_of_reindex_eq headTailEquiv rfl

/-- Unconditional Schur reduction for drivers that check the pivot separately. -/
noncomputable def headSchurReduction
    (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] [Ring R] [Inv R] :
    ReductionMethod ι ι (TailIdx ι) (TailIdx ι) R :=
  headSchurReductionWith ι (fun _ => True)

end MatDecompFormal.Framework

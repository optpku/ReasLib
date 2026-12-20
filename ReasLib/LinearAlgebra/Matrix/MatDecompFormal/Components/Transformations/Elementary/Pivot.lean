/-
Copyright (c) 2026 Wanli Ma, Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Wanli Ma, Zichen Wang
Source: https://github.com/wl-ma/MatDecompFormal
-/
import Mathlib.LinearAlgebra.Matrix.Swap
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Abstractions.Transformation
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.HeadTail

/-!
# Pivoting Transformation

This file provides the active pivoting transformation used by the refactored
PLU path. On a finite nonempty linearly ordered index type, it either certifies
that the distinguished head pivot is already nonzero, certifies that the whole
head column is zero, or swaps a row with a nonzero head-column entry into the
head position.
-/

namespace MatDecompFormal.Components.Transformations.Elementary

open Matrix
open MatDecompFormal.Abstractions
open MatDecompFormal.Framework

section Pivot

variable {ι R : Type*}
variable [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
variable [Semiring R]

/-- The PLU pivoting goal: either the head pivot is nonzero, or the whole head column vanishes. -/
def PivotReady (A : Matrix ι ι R) : Prop :=
  A (headElem (α := ι)) (headElem (α := ι)) ≠ 0 ∨
    ∀ i, A i (headElem (α := ι)) = 0

private noncomputable def selectPivotRow (A : Matrix ι ι R) (hA : ¬ PivotReady A) :
    {i : ι // A i (headElem (α := ι)) ≠ 0} := by
  classical
  have h_not_zero_col : ¬ ∀ i, A i (headElem (α := ι)) = 0 := by
    intro hcol
    exact hA (Or.inr hcol)
  exact Classical.indefiniteDescription _ (not_forall.mp h_not_zero_col)

/--
The pivoting goal is a nonzero head diagonal entry or a vanishing head column.
When the goal fails, select a row with a nonzero entry in the head column and
swap it into the head position by left multiplication.
-/
noncomputable def pivotToHeadOrZero : Transformation (Matrix ι ι R) where
  T := ι
  Goal := PivotReady
  decGoal := by
    classical
    intro A
    dsimp [PivotReady]
    infer_instance
  apply i A := Matrix.swap R (headElem (α := ι)) i * A
  find A hA := (selectPivotRow A hA).val
  find_spec := by
    intro A hA
    left
    rw [Matrix.swap_mul_apply_left]
    exact (selectPivotRow A hA).property

/-- If the pivoting goal fails, the selected row swap makes the head diagonal entry nonzero. -/
theorem pivotToHeadOrZero_apply_find_ne_zero (A : Matrix ι ι R) (hA : ¬ PivotReady A) :
    (pivotToHeadOrZero.apply (pivotToHeadOrZero.find A hA) A)
      (headElem (α := ι)) (headElem (α := ι)) ≠ 0 := by
  change (Matrix.swap R (headElem (α := ι)) (selectPivotRow A hA).val * A)
    (headElem (α := ι)) (headElem (α := ι)) ≠ 0
  rw [Matrix.swap_mul_apply_left]
  exact (selectPivotRow A hA).property

end Pivot

end MatDecompFormal.Components.Transformations.Elementary

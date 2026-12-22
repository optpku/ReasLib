/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Reductions.HeadSchur
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.DecompositionDriver
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.HeadTail
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Abstractions.ReductionCombinators
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Reductions.ZeroColumn
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Transformations.Elementary.Pivot

/-!
# PLU Strategy Core

One PLU elimination step on a finite nonempty ordered index type searches for
a nonzero entry in the head column when a pivot swap is needed. The step
slices to the Schur complement at a nonzero head pivot or to the lower-right
block when the head column vanishes, decreasing the number of indices.
-/

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework
open MatDecompFormal.Abstractions
open MatDecompFormal.Components.Reductions
open MatDecompFormal.Components.Transformations.Elementary

variable {R : Type*}

/-- Zero-column branch: the whole head column vanishes. -/
def PLUZeroColumnReady
    (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] [Zero R]
    (A : Matrix ι ι R) : Prop :=
  ∀ i, A i (headElem (α := ι)) = 0

/-- Combined PLU slicing goal used by the active pivot transform and reduction. -/
def PLUSliceable
    (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] [Zero R]
    (A : Matrix ι ι R) : Prop :=
  headPivotReady ι A ∨ PLUZeroColumnReady ι A

/-- Pivot-ready Schur-complement reduction. -/
noncomputable def pluPivotSchurReduction
    (ι : Type)
    [Fintype ι] [LinearOrder ι] [Nonempty ι] [Ring R] [Inv R] :
    ReductionMethod ι ι (TailIdx ι) (TailIdx ι) R :=
  headSchurReductionWith ι (headPivotReady ι)

/-- Zero-column lower-right block reduction. -/
noncomputable def pluZeroColumnReduction
    (ι : Type)
    [Fintype ι] [LinearOrder ι] [Nonempty ι] [Zero R] :
    ReductionMethod ι ι (TailIdx ι) (TailIdx ι) R :=
  ZeroColumnMethod
    (headTailEquiv (α := ι))
    (headTailEquiv (α := ι))

/-- Active PLU reduction: pivot-ready branch first, zero-column branch second. -/
noncomputable def pluHeadTailReduction
    (ι : Type)
    [Fintype ι] [LinearOrder ι] [Nonempty ι] [Ring R] [Inv R] :
    ReductionMethod ι ι (TailIdx ι) (TailIdx ι) R :=
  ReductionMethod.try_else
    (pluPivotSchurReduction ι)
    (pluZeroColumnReduction ι)

/-- One PLU elimination step. If the head pivot is zero and the head column
has a nonzero entry, swap a row containing such an entry into the head position.
Slice to the Schur complement at a nonzero head pivot or to the lower-right
block at a zero head column. The number of indices is fixed by a row swap
and strictly decreases on slicing to the tail. -/
noncomputable def pluHeadTailSubmatrixStrategyCore [Ring R] [Inv R] : SquareStrategyCore R where
  SliceIdx := fun {ι} fι dι oι nι => @TailIdx ι fι oι nι
  sliceFintype := by
    intro ι fι dι oι nι
    infer_instance
  sliceDecEq := by
    intro ι fι dι oι nι
    infer_instance
  sliceLinearOrder := by
    intro ι fι dι oι nι
    infer_instance
  strategy := by
    intro ι fι dι oι nι
    refine
      { transform := pivotToHeadOrZero
        reduction := pluHeadTailReduction ι
        goal_is_sliceable := by
          funext A
          apply propext
          constructor
          · intro h
            rcases h with h | h
            · exact Or.inl h
            · exact Or.inr (by
                simpa [pluZeroColumnReduction, ZeroColumnMethod,
                  Framework.headTailEquiv_symm_apply_inl] using h)
          · intro h
            rcases h with h | h
            · exact Or.inl h
            · exact Or.inr (by
                simpa [pluZeroColumnReduction, ZeroColumnMethod,
                  Framework.headTailEquiv_symm_apply_inl] using h)
        μ := fun _ => Fintype.card ι
        μ_slice := fun _ => Fintype.card (TailIdx ι)
        μ_mono := ?_
        slice_progress := ?_ }
    · intro A t
      simp
    · intro A hA
      have hlt : Fintype.card (TailIdx ι) < Fintype.card ι := by
        simpa [TailIdx] using
          (Fintype.card_subtype_lt
            (p := fun a : ι => a ≠ headElem (α := ι))
            (x := headElem (α := ι))
            (by simp))
      simpa using hlt
  μ_eq := by
    intro ι fι dι oι nι A
    rfl
  μ_slice_eq := by
    intro ι fι dι oι nι B
    rfl

end MatDecompFormal.Instances

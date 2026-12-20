/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.DecompositionDriver
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.HeadTail
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.PLU.Strategy
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.LU.Details
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# LU Strategy Core

The no-pivot LU strategy uses the identity transformation and descends to the
tail Schur complement. Slicing and reconstruction are defined for every input
matrix. The recursive readiness predicates express the nonzero-pivot
conditions for factorization at steps above dimension one.
-/

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework
open MatDecompFormal.Abstractions

variable {R : Type*}

/-- The tail of a finite linearly ordered index type is the subtype of indices
other than its minimum. -/
abbrev LUTailIdx (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] :=
  PLUTailIdx ι

/-- The diagonal entry of `A` at the minimum index is nonzero. -/
def LUPivotReady
    (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] [Zero R]
    (A : Matrix ι ι R) : Prop :=
  PLUPivotReady ι A

/-- Reindex both axes of `A` along the head-tail equivalence, sending the
minimum index to the `Unit` summand and all other indices to the tail. -/
noncomputable def luHeadTailPlain
    (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι R) : Matrix (Unit ⊕ LUTailIdx ι) (Unit ⊕ LUTailIdx ι) R :=
  pluHeadTailPlain ι A

/-- The lower multiplier is the lower-left block of the reindexed matrix
multiplied on the right by the one-entry matrix of the supplied scalar inverse
of the head pivot. -/
noncomputable def luPivotLowerFactor
    (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] [Semiring R] [Inv R]
    (A : Matrix ι ι R) : Matrix (LUTailIdx ι) Unit R :=
  pluPivotLowerFactor ι A

/-- The Schur slice is the lower-right block of the reindexed matrix minus the
lower multiplier times the upper-right block. -/
noncomputable def luSchurSlice
    (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] [Ring R] [Inv R]
    (A : Matrix ι ι R) : Matrix (LUTailIdx ι) (LUTailIdx ι) R :=
  pluSchurSlice ι A

private lemma luTailIdx_card_lt
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] :
    Fintype.card (LUTailIdx ι) < Fintype.card ι := by
  simpa [LUTailIdx, PLUTailIdx] using
    (Fintype.card_subtype_lt
      (p := fun a : ι => a ≠ headElem (α := ι))
      (x := headElem (α := ι))
      (by simp))

/-- No-pivot LU readiness holds automatically in dimensions zero and one.
Above dimension one, the head pivot must be nonzero and the Schur slice must
satisfy the same condition. -/
noncomputable def LURecursivePivotReady
    {R : Type*} [DivisionRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι R) : Prop :=
  if hbase : Fintype.card ι ≤ 1 then
    True
  else
    have hcard : 1 < Fintype.card ι := Nat.lt_of_not_ge hbase
    have hι : Nonempty ι := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hcard)
    @LUPivotReady R ι _ _ hι _ A ∧
      LURecursivePivotReady (@luSchurSlice R ι _ _ hι _ _ A)
termination_by Fintype.card ι
decreasing_by
  have hcard : 1 < Fintype.card ι := Nat.lt_of_not_ge hbase
  have hι : Nonempty ι := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hcard)
  exact @luTailIdx_card_lt ι _ _ _ hι

/-- The recursive determinant criterion for no-pivot LU holds automatically in
dimensions zero and one. Above dimension one, the `1 × 1` leading principal
block after head-tail reindexing must have nonzero determinant and the Schur
slice must satisfy the same criterion. -/
noncomputable def HasNoZeroLUPivots
    {R : Type*} [Field R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι R) : Prop :=
  if hbase : Fintype.card ι ≤ 1 then
    True
  else
    have hcard : 1 < Fintype.card ι := Nat.lt_of_not_ge hbase
    have hι : Nonempty ι := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hcard)
    (@luHeadTailPlain R ι _ _ hι A).toBlocks₁₁.det ≠ 0 ∧
      HasNoZeroLUPivots (@luSchurSlice R ι _ _ hι _ _ A)
termination_by Fintype.card ι
decreasing_by
  have hcard : 1 < Fintype.card ι := Nat.lt_of_not_ge hbase
  have hι : Nonempty ι := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hcard)
  exact @luTailIdx_card_lt ι _ _ _ hι

/-- Every square matrix of dimension at most one satisfies recursive no-pivot
LU readiness. -/
lemma luRecursivePivotReady_of_card_le_one
    {R : Type*} [DivisionRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι R} (hbase : Fintype.card ι ≤ 1) :
    LURecursivePivotReady A := by
  rw [LURecursivePivotReady]
  simp [hbase]

/-- Every square matrix of dimension at most one satisfies the recursive
determinant criterion, including the zero singleton matrix. -/
lemma hasNoZeroLUPivots_of_card_le_one
    {R : Type*} [Field R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι R} (hbase : Fintype.card ι ≤ 1) :
    HasNoZeroLUPivots A := by
  rw [HasNoZeroLUPivots]
  simp [hbase]

/-- Above dimension one, recursive no-pivot LU readiness is equivalent to
nonvanishing of the head entry and readiness of the Schur slice. -/
lemma luRecursivePivotReady_step_iff
    {R : Type*} [DivisionRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    [Nontrivial ι]
    {A : Matrix ι ι R} (hbase : ¬ Fintype.card ι ≤ 1) :
    LURecursivePivotReady A ↔
      LUPivotReady ι A ∧ LURecursivePivotReady (luSchurSlice ι A) := by
  rw [LURecursivePivotReady]
  simp [hbase]

/-- Above dimension one, the recursive determinant criterion is equivalent to
nonvanishing of the leading block determinant and the same criterion on the
Schur slice. -/
lemma hasNoZeroLUPivots_step_iff
    {R : Type*} [Field R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    [Nontrivial ι]
    {A : Matrix ι ι R} (hbase : ¬ Fintype.card ι ≤ 1) :
    HasNoZeroLUPivots A ↔
      (luHeadTailPlain ι A).toBlocks₁₁.det ≠ 0 ∧
        HasNoZeroLUPivots (luSchurSlice ι A) := by
  rw [HasNoZeroLUPivots]
  simp [hbase]

/-- The determinant of the one-entry leading block is nonzero exactly when
the diagonal entry at the minimum index is nonzero. -/
lemma luHeadPivotDet_ne_zero_iff
    {R : Type*} [Field R]
    {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι R) :
    (luHeadTailPlain ι A).toBlocks₁₁.det ≠ 0 ↔ LUPivotReady ι A := by
  classical
  rw [Matrix.det_eq_elem_of_subsingleton _ ()]
  simp [LUPivotReady, PLUPivotReady, luHeadTailPlain, pluHeadTailPlain, Matrix.toBlocks₁₁]

/-- Over a field, nonvanishing of the leading block determinants along
Schur descent is equivalent to nonvanishing of the corresponding scalar
pivots. Both criteria hold automatically once the dimension is at most one. -/
theorem hasNoZeroLUPivots_iff_recursivePivotReady
    {R : Type*} [Field R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι R} :
    HasNoZeroLUPivots A ↔ LURecursivePivotReady A := by
  classical
  by_cases hbase : Fintype.card ι ≤ 1
  · rw [HasNoZeroLUPivots, LURecursivePivotReady]
    simp [hbase]
  · have hcard : 1 < Fintype.card ι := Nat.lt_of_not_ge hbase
    have hι : Nonempty ι := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hcard)
    have hnontrivial : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hcard
    rw [@hasNoZeroLUPivots_step_iff R _ ι _ _ _ hι hnontrivial A hbase,
      @luRecursivePivotReady_step_iff R _ ι _ _ _ hι hnontrivial A hbase]
    exact and_congr (@luHeadPivotDet_ne_zero_iff R _ ι _ _ hι A)
      (hasNoZeroLUPivots_iff_recursivePivotReady (A := @luSchurSlice R ι _ _ hι _ _ A))
termination_by Fintype.card ι
decreasing_by
  have hcard : 1 < Fintype.card ι := Nat.lt_of_not_ge hbase
  have hι : Nonempty ι := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hcard)
  exact @luTailIdx_card_lt ι _ _ _ hι

/-- Slice any matrix to its Schur complement and reconstruct by adding the
lower multiplier times the upper-right block back to the supplied slice.
Reconstruction from the original slice follows by additive cancellation for
any supplied scalar inverse operation. -/
noncomputable def luSchurReduction
    (ι : Type*)
    [Fintype ι] [LinearOrder ι] [Nonempty ι] [Ring R] [Inv R] :
    ReductionMethod ι ι (LUTailIdx ι) (LUTailIdx ι) R where
  IsSliceable := fun _ => True
  slice := fun A _hA => luSchurSlice ι A
  reconstruct := fun A _hA slice_sol =>
    let A' := luHeadTailPlain ι A
    let A₁₁ := A'.toBlocks₁₁
    let A₁₂ := A'.toBlocks₁₂
    let A₂₁ := A'.toBlocks₂₁
    let L₂₁ := luPivotLowerFactor ι A
    let A₂₂ := slice_sol + L₂₁ * A₁₂
    (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).reindex
      (headTailEquiv (α := ι)).symm (headTailEquiv (α := ι)).symm
  reconstruct_slice_eq := by
    intro A _
    classical
    let A' : Matrix (Unit ⊕ LUTailIdx ι) (Unit ⊕ LUTailIdx ι) R :=
      Matrix.reindex (headTailEquiv (α := ι)) (headTailEquiv (α := ι)) A
    let Hinv : Matrix Unit Unit R := pluHeadInv ι A
    have h_reconstructed_eq_A' :
        fromBlocks A'.toBlocks₁₁ A'.toBlocks₁₂ A'.toBlocks₂₁
          (A'.toBlocks₂₂ - (A'.toBlocks₂₁ * Hinv) * A'.toBlocks₁₂ +
            (A'.toBlocks₂₁ * Hinv) * A'.toBlocks₁₂) = A' := by
      have h22 :
          A'.toBlocks₂₂ - (A'.toBlocks₂₁ * Hinv) * A'.toBlocks₁₂ +
              (A'.toBlocks₂₁ * Hinv) * A'.toBlocks₁₂ = A'.toBlocks₂₂ := by
        abel
      rw [h22]
      exact fromBlocks_toBlocks A'
    change
      (fromBlocks A'.toBlocks₁₁ A'.toBlocks₁₂ A'.toBlocks₂₁
        (A'.toBlocks₂₂ - A'.toBlocks₂₁ * Hinv * A'.toBlocks₁₂ +
          A'.toBlocks₂₁ * Hinv * A'.toBlocks₁₂)).reindex
          (headTailEquiv (α := ι)).symm (headTailEquiv (α := ι)).symm = A
    rw [h_reconstructed_eq_A']
    ext i j
    simp [A']

/-- The no-pivot LU strategy over a division ring uses the identity transform
and descends to the Schur slice, strictly decreasing the index cardinality.
Recursive pivot readiness supplies the separate condition for factorization. -/
noncomputable def lu_strategy_core [DivisionRing R] : SquareStrategyCore R where
  SliceIdx := fun {ι} fι dι oι nι => @LUTailIdx ι fι oι nι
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
      { transform := trivialSquareTransform _
        reduction := luSchurReduction ι
        goal_is_sliceable := by rfl
        μ := fun _ => Fintype.card ι
        μ_slice := fun _ => Fintype.card (LUTailIdx ι)
        μ_mono := ?_
        slice_progress := ?_ }
    · intro A t
      cases t
      simp
    · intro A hA
      simpa using luTailIdx_card_lt ι
  μ_eq := by
    intro ι fι dι oι nι A
    rfl
  μ_slice_eq := by
    intro ι fι dι oι nι B
    rfl

end MatDecompFormal.Instances

/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Reductions.HeadSchur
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
    @headPivotReady R ι _ _ hι _ A ∧
      LURecursivePivotReady (@headSchurSlice R ι _ _ hι _ _ A)
termination_by Fintype.card ι
decreasing_by
  have hcard : 1 < Fintype.card ι := Nat.lt_of_not_ge hbase
  have hι : Nonempty ι := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hcard)
  exact @headTail_card_lt ι _ _ hι inferInstance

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
    (@headTailMatrix R ι _ _ hι A).toBlocks₁₁.det ≠ 0 ∧
      HasNoZeroLUPivots (@headSchurSlice R ι _ _ hι _ _ A)
termination_by Fintype.card ι
decreasing_by
  have hcard : 1 < Fintype.card ι := Nat.lt_of_not_ge hbase
  have hι : Nonempty ι := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hcard)
  exact @headTail_card_lt ι _ _ hι inferInstance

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
      headPivotReady ι A ∧ LURecursivePivotReady (headSchurSlice ι A) := by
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
      (headTailMatrix ι A).toBlocks₁₁.det ≠ 0 ∧
        HasNoZeroLUPivots (headSchurSlice ι A) := by
  rw [HasNoZeroLUPivots]
  simp [hbase]

/-- The determinant of the one-entry leading block is nonzero exactly when
the diagonal entry at the minimum index is nonzero. -/
lemma luHeadPivotDet_ne_zero_iff
    {R : Type*} [Field R]
    {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι R) :
    (headTailMatrix ι A).toBlocks₁₁.det ≠ 0 ↔ headPivotReady ι A := by
  classical
  rw [Matrix.det_eq_elem_of_subsingleton _ ()]
  simp [headPivotReady, headTailMatrix, Matrix.toBlocks₁₁]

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
      (hasNoZeroLUPivots_iff_recursivePivotReady (A := @headSchurSlice R ι _ _ hι _ _ A))
termination_by Fintype.card ι
decreasing_by
  have hcard : 1 < Fintype.card ι := Nat.lt_of_not_ge hbase
  have hι : Nonempty ι := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hcard)
  exact @headTail_card_lt ι _ _ hι inferInstance

/-- The no-pivot LU strategy over a division ring uses the identity transform
and descends to the Schur slice, strictly decreasing the index cardinality.
Recursive pivot readiness supplies the separate condition for factorization. -/
noncomputable def lu_strategy_core [DivisionRing R] : SquareStrategyCore R where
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
      { transform := trivialSquareTransform _
        reduction := headSchurReduction ι
        goal_is_sliceable := by rfl
        μ := fun _ => Fintype.card ι
        μ_slice := fun _ => Fintype.card (TailIdx ι)
        μ_mono := ?_
        slice_progress := ?_ }
    · intro A t
      cases t
      simp
    · intro A hA
      exact headTail_card_lt (α := ι)
  μ_eq := by
    intro ι fι dι oι nι A
    rfl
  μ_slice_eq := by
    intro ι fι dι oι nι B
    rfl

end MatDecompFormal.Instances

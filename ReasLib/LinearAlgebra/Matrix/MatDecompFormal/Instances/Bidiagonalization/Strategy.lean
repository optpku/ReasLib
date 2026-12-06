/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Reductions.Submatrix
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.DecompositionDriver
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.HeadTail
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Bidiagonalization.Details

/-!
# Bidiagonalization Strategy Core

The rectangular descent strategies take one-step unitary oracles and recurse on
the lower-right head-tail block, decreasing the minimum of the two dimensions.
The boundary-aware strategy permits the first superdiagonal entry to survive and
requires the right unitary factor to fix the head coordinate.
-/

universe u v

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Abstractions
open MatDecompFormal.Components.Reductions
open MatDecompFormal.Framework

variable {𝕜 : Type v} [RCLike 𝕜]

/-- Row tail index obtained by removing the distinguished head row. -/
abbrev BidiagonalRowTail
    (m : Type u) [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m] :=
  { i : m // i ≠ headElem (α := m) }

/-- Column tail index obtained by removing the distinguished head column. -/
abbrev BidiagonalColTail
    (n : Type u) [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n] :=
  { j : n // j ≠ headElem (α := n) }

/-- Removing the minimum index on each axis strictly decreases the smaller
of the row and column cardinalities. -/
theorem bidiagonal_tail_min_card_lt
    {m n : Type u}
    [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    (_hm : 0 < Fintype.card m) (_hn : 0 < Fintype.card n) :
    Nat.min
      (Fintype.card (BidiagonalRowTail m))
      (Fintype.card (BidiagonalColTail n)) <
    Nat.min (Fintype.card m) (Fintype.card n) := by
  have hrow :
      Fintype.card (BidiagonalRowTail m) < Fintype.card m :=
    headTail_card_lt (α := m)
  have hcol :
      Fintype.card (BidiagonalColTail n) < Fintype.card n :=
    headTail_card_lt (α := n)
  have hmin_row :
      Nat.min (Fintype.card (BidiagonalRowTail m)) (Fintype.card (BidiagonalColTail n)) <
        Fintype.card m :=
    lt_of_le_of_lt (Nat.min_le_left _ _) hrow
  have hmin_col :
      Nat.min (Fintype.card (BidiagonalRowTail m)) (Fintype.card (BidiagonalColTail n)) <
        Fintype.card n :=
    lt_of_le_of_lt (Nat.min_le_right _ _) hcol
  exact lt_min hmin_row hmin_col

/-- The two off-diagonal head-tail blocks vanish, allowing block-diagonal
recursive lifting from the lower-right block. -/
def BidiagonalizationReady
    (m n : Type u) [Fintype m] [LinearOrder m] [Nonempty m]
    [DecidableEq m] [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    (A : Matrix m n 𝕜) : Prop :=
  let A' := Matrix.reindex (headTailLexEquiv (α := m)) (headTailLexEquiv (α := n)) A
  (∀ i : BidiagonalRowTail m, A'.toBlocks₂₁ i () = 0) ∧
    ∀ j : BidiagonalColTail n,
      A'.toBlocks₁₂ () j = 0

/-- Block readiness is equivalent to vanishing in the head column below the
head row and in the head row beyond the head column. -/
theorem bidiagonalizationReady_iff
    (m n : Type u) [Fintype m] [LinearOrder m] [Nonempty m]
    [DecidableEq m] [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    (A : Matrix m n 𝕜) :
    BidiagonalizationReady m n A ↔
      (∀ i : BidiagonalRowTail m, A i (headElem (α := n)) = 0) ∧
        ∀ j : BidiagonalColTail n, A (headElem (α := m)) j = 0 := by
  simp only [BidiagonalizationReady, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂,
    Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    headTailLexEquiv, Equiv.symm_trans_apply, sumToLexEquiv_symm_apply_inl_raw,
    sumToLexEquiv_symm_apply_inr_raw, headTailEquiv_symm_apply_inl, headTailEquiv_symm_apply_inr]

/--
Boundary-aware readiness for the classical bidiagonal recursion: the head
column is zero below the head row, and the head row is zero in every tail
column of positive rank.
-/
def BidiagonalizationBoundaryReady
    (m n : Type u) [Fintype m] [LinearOrder m] [Nonempty m]
    [DecidableEq m] [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    (A : Matrix m n 𝕜) : Prop :=
  let A' := Matrix.reindex (headTailLexEquiv (α := m)) (headTailLexEquiv (α := n)) A
  (∀ i : BidiagonalRowTail m, A'.toBlocks₂₁ i () = 0) ∧
    ∀ j : BidiagonalColTail n,
      0 < finiteOrderRank (BidiagonalColTail n) j → A'.toBlocks₁₂ () j = 0

/-- Boundary readiness is equivalent to vanishing below the head in the head
column and at every positive tail rank in the head row. -/
theorem bidiagonalizationBoundaryReady_iff
    (m n : Type u) [Fintype m] [LinearOrder m] [Nonempty m]
    [DecidableEq m] [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    (A : Matrix m n 𝕜) :
    BidiagonalizationBoundaryReady m n A ↔
      (∀ i : BidiagonalRowTail m, A i (headElem (α := n)) = 0) ∧
        ∀ j : BidiagonalColTail n,
          0 < finiteOrderRank (BidiagonalColTail n) j → A (headElem (α := m)) j = 0 := by
  simp only [BidiagonalizationBoundaryReady, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂,
    Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    headTailLexEquiv, Equiv.symm_trans_apply, sumToLexEquiv_symm_apply_inl_raw,
    sumToLexEquiv_symm_apply_inr_raw, headTailEquiv_symm_apply_inl, headTailEquiv_symm_apply_inr]

/-- Classical decidability of vanishing in both off-diagonal head-tail blocks. -/
noncomputable instance bidiagonalizationDescentReadyDecidable
    (m n : Type u) [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n] :
    DecidablePred (BidiagonalizationReady m n : Matrix m n 𝕜 → Prop) :=
  fun A => Classical.propDecidable (BidiagonalizationReady m n A)

/-- Classical decidability of the head-column and positive-tail-rank vanishing conditions. -/
noncomputable instance bidiagonalizationBoundaryDescentReadyDecidable
    (m n : Type u) [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n] :
    DecidablePred (BidiagonalizationBoundaryReady m n : Matrix m n 𝕜 → Prop) :=
  fun A => Classical.propDecidable (BidiagonalizationBoundaryReady m n A)

/-- An oracle assigning unitary factors `U A` and `V A` to each matrix `A` so
that `(U A)ᴴ * A * V A` has zero off-diagonal head-tail blocks. -/
structure BidiagonalizationStepOracle
    (𝕜 : Type v) [RCLike 𝕜]
    (m n : Type u) [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n] where
  U : Matrix m n 𝕜 → Matrix m m 𝕜
  V : Matrix m n 𝕜 → Matrix n n 𝕜
  unitary_U : ∀ A, IsUnitaryMatrix (U A)
  unitary_V : ∀ A, IsUnitaryMatrix (V A)
  ready : ∀ A, BidiagonalizationReady m n ((U A)ᴴ * A * (V A))

/--
An oracle assigning unitary factors `U A` and `V A` to each matrix `A` so that
`(U A)ᴴ * A * V A` is boundary-ready. The head row of `V A` equals that of the
identity, preserving the fixed-right-head condition under transport.
-/
structure BidiagonalizationBoundaryStepOracle
    (𝕜 : Type v) [RCLike 𝕜]
    (m n : Type u) [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n] where
  U : Matrix m n 𝕜 → Matrix m m 𝕜
  V : Matrix m n 𝕜 → Matrix n n 𝕜
  unitary_U : ∀ A, IsUnitaryMatrix (U A)
  unitary_V : ∀ A, IsUnitaryMatrix (V A)
  fixed_V_head :
    ∀ A j, V A (headElem (α := n)) j = if j = headElem (α := n) then 1 else 0
  ready : ∀ A, BidiagonalizationBoundaryReady m n ((U A)ᴴ * A * (V A))

/-- Apply `Uᴴ * A * V` with unitary factors, using the oracle to obtain zero
off-diagonal head-tail blocks. -/
noncomputable def bidiagonalizationTwoSidedUnitaryTransform
    (𝕜 : Type v) [RCLike 𝕜]
    (m n : Type u) [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    (oracle : BidiagonalizationStepOracle 𝕜 m n) :
    Transformation (Matrix m n 𝕜) where
  T :=
    { UV : Matrix m m 𝕜 × Matrix n n 𝕜 //
      IsUnitaryMatrix UV.1 ∧ IsUnitaryMatrix UV.2 }
  Goal := BidiagonalizationReady m n
  decGoal := bidiagonalizationDescentReadyDecidable m n
  apply := fun UV A => UV.1.1ᴴ * A * UV.1.2
  find := fun A _h =>
    ⟨(oracle.U A, oracle.V A), oracle.unitary_U A, oracle.unitary_V A⟩
  find_spec := by
    intro A _h
    exact oracle.ready A

/-- Apply `Uᴴ * A * V` with unitary factors whose right factor fixes the head
coordinate, using the oracle to obtain boundary readiness. -/
noncomputable def bidiagonalizationBoundaryTwoSidedUnitaryTransform
    (𝕜 : Type v) [RCLike 𝕜]
    (m n : Type u) [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    (oracle : BidiagonalizationBoundaryStepOracle 𝕜 m n) :
    Transformation (Matrix m n 𝕜) where
  T :=
    { UV : Matrix m m 𝕜 × Matrix n n 𝕜 //
      IsUnitaryMatrix UV.1 ∧ IsUnitaryMatrix UV.2 ∧
        (∀ j : n, UV.2 (headElem (α := n)) j =
          if j = headElem (α := n) then 1 else 0) }
  Goal := BidiagonalizationBoundaryReady m n
  decGoal := bidiagonalizationBoundaryDescentReadyDecidable m n
  apply := fun UV A => UV.1.1ᴴ * A * UV.1.2
  find := fun A _h =>
    ⟨(oracle.U A, oracle.V A), oracle.unitary_U A, oracle.unitary_V A,
      oracle.fixed_V_head A⟩
  find_spec := by
    intro A _h
    exact oracle.ready A

/-- Head-tail lower-right-block reduction for a ready bidiagonalization state. -/
noncomputable def bidiagonalizationHeadTailReduction
    (𝕜 : Type v) [RCLike 𝕜]
    (m n : Type u) [Fintype m] [LinearOrder m] [Nonempty m]
    [DecidableEq m] [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n] :
    ReductionMethod m n (BidiagonalRowTail m) (BidiagonalColTail n) 𝕜 :=
  SubmatrixMethod
    (headTailLexEquiv (α := m))
    (headTailLexEquiv (α := n))
    (BidiagonalizationReady m n)

/-- Head-tail lower-right-block reduction for a boundary-ready state. -/
noncomputable def bidiagonalizationBoundaryHeadTailReduction
    (𝕜 : Type v) [RCLike 𝕜]
    (m n : Type u) [Fintype m] [LinearOrder m] [Nonempty m]
    [DecidableEq m] [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n] :
    ReductionMethod m n (BidiagonalRowTail m) (BidiagonalColTail n) 𝕜 :=
  SubmatrixMethod
    (headTailLexEquiv (α := m))
    (headTailLexEquiv (α := n))
    (BidiagonalizationBoundaryReady m n)

/-- Use the supplied oracle family to separate the head row and column before
descending to the lower-right block, measured by the smaller dimension. -/
noncomputable def bidiagonalization_strategy_core
    (𝕜 : Type v) [RCLike 𝕜]
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        BidiagonalizationStepOracle 𝕜 m n) :
    RectStrategyCore 𝕜 where
  RowSliceIdx := fun {m n} fm dm om nm _ _ _ _ => @BidiagonalRowTail m fm dm om nm
  ColSliceIdx := fun {m n} _ _ _ _ fn dn on nn => @BidiagonalColTail n fn dn on nn
  rowSliceFintype := by
    intro m n fm dm om nm fn dn on nn
    infer_instance
  rowSliceDecEq := by
    intro m n fm dm om nm fn dn on nn
    infer_instance
  rowSliceLinearOrder := by
    intro m n fm dm om nm fn dn on nn
    infer_instance
  colSliceFintype := by
    intro m n fm dm om nm fn dn on nn
    infer_instance
  colSliceDecEq := by
    intro m n fm dm om nm fn dn on nn
    infer_instance
  colSliceLinearOrder := by
    intro m n fm dm om nm fn dn on nn
    infer_instance
  strategy := by
    intro m n fm dm om nm fn dn on nn
    exact
      { transform :=
          bidiagonalizationTwoSidedUnitaryTransform 𝕜 m n
            (oracle (m := m) (n := n))
        reduction := bidiagonalizationHeadTailReduction 𝕜 m n
        goal_is_sliceable := rfl
        μ := fun _ => Nat.min (Fintype.card m) (Fintype.card n)
        μ_slice := fun _ =>
          Nat.min (Fintype.card (BidiagonalRowTail m)) (Fintype.card (BidiagonalColTail n))
        μ_mono := by
          intro A t
          simp
        slice_progress := by
          intro A hA
          exact bidiagonal_tail_min_card_lt
            (m := m) (n := n)
            (by simpa using Fintype.card_pos_iff.mpr nm)
            (by simpa using Fintype.card_pos_iff.mpr nn) }
  μ_eq := by
    intro m n fm dm om nm fn dn on nn A
    rfl
  μ_slice_eq := by
    intro m n fm dm om nm fn dn on nn B
    rfl

/-- Use the supplied fixed-right-head oracle family to establish boundary
readiness before descending to the lower-right block, measured by the smaller dimension. -/
noncomputable def bidiagonalization_boundary_strategy_core
    (𝕜 : Type v) [RCLike 𝕜]
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        BidiagonalizationBoundaryStepOracle 𝕜 m n) :
    RectStrategyCore 𝕜 where
  RowSliceIdx := fun {m n} fm dm om nm _ _ _ _ => @BidiagonalRowTail m fm dm om nm
  ColSliceIdx := fun {m n} _ _ _ _ fn dn on nn => @BidiagonalColTail n fn dn on nn
  rowSliceFintype := by
    intro m n fm dm om nm fn dn on nn
    infer_instance
  rowSliceDecEq := by
    intro m n fm dm om nm fn dn on nn
    infer_instance
  rowSliceLinearOrder := by
    intro m n fm dm om nm fn dn on nn
    infer_instance
  colSliceFintype := by
    intro m n fm dm om nm fn dn on nn
    infer_instance
  colSliceDecEq := by
    intro m n fm dm om nm fn dn on nn
    infer_instance
  colSliceLinearOrder := by
    intro m n fm dm om nm fn dn on nn
    infer_instance
  strategy := by
    intro m n fm dm om nm fn dn on nn
    exact
      { transform :=
          bidiagonalizationBoundaryTwoSidedUnitaryTransform 𝕜 m n
            (oracle (m := m) (n := n))
        reduction := bidiagonalizationBoundaryHeadTailReduction 𝕜 m n
        goal_is_sliceable := rfl
        μ := fun _ => Nat.min (Fintype.card m) (Fintype.card n)
        μ_slice := fun _ =>
          Nat.min (Fintype.card (BidiagonalRowTail m)) (Fintype.card (BidiagonalColTail n))
        μ_mono := by
          intro A t
          simp
        slice_progress := by
          intro A hA
          exact bidiagonal_tail_min_card_lt
            (m := m) (n := n)
            (by simpa using Fintype.card_pos_iff.mpr nm)
            (by simpa using Fintype.card_pos_iff.mpr nn) }
  μ_eq := by
    intro m n fm dm om nm fn dn on nn A
    rfl
  μ_slice_eq := by
    intro m n fm dm om nm fn dn on nn B
    rfl

end MatDecompFormal.Instances

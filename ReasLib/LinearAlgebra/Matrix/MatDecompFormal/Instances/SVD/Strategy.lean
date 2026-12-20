/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Reductions.Submatrix
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.DecompositionDriver
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.HeadTail
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.SVD.Details

/-!
# SVD Strategy Core

The rectangular SVD descent strategy is parameterized by a chosen family of
`SVDSimilarityOracle`s, one for each pair of nonempty row and column index types.
Each oracle supplies left and right unitary factors that make the head row and
column decouple, with a nonnegative head scalar that may be zero.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Abstractions
open MatDecompFormal.Components.Reductions
open MatDecompFormal.Framework

/-- Row tail index obtained by removing the distinguished head row. -/
abbrev SVDTailRowIdx (m : Type*) [Fintype m] [LinearOrder m] [Nonempty m] :=
  { i : m // i ≠ headElem (α := m) }

/-- Column tail index obtained by removing the distinguished head column. -/
abbrev SVDTailColIdx (n : Type*) [Fintype n] [LinearOrder n] [Nonempty n] :=
  { j : n // j ≠ headElem (α := n) }

/--
For nonempty row and column index types, a matrix is block-ready if the two
off-diagonal head blocks vanish after head-tail reindexing and the top-left
entry is a nonnegative real scalar, possibly zero.
-/
def SVDBlockReady
    (m n : Type*) [Fintype m] [LinearOrder m] [Nonempty m]
    [Fintype n] [LinearOrder n] [Nonempty n]
    (A : Matrix m n ℂ) : Prop :=
  let A' := Matrix.reindex (headTailEquiv (α := m)) (headTailEquiv (α := n)) A
  ∃ σ : ℝ, 0 ≤ σ ∧ A'.toBlocks₁₁ = (fun _ _ : Unit => (σ : ℂ)) ∧
    A'.toBlocks₁₂ = 0 ∧ A'.toBlocks₂₁ = 0

/-- Block readiness is equivalent to a nonnegative real entry at the two
minima and zero entries elsewhere in the minimum row and minimum column. -/
theorem svdBlockReady_iff
    (m n : Type*) [Fintype m] [LinearOrder m] [Nonempty m]
    [Fintype n] [LinearOrder n] [Nonempty n]
    (A : Matrix m n ℂ) :
    SVDBlockReady m n A ↔
      ∃ σ : ℝ, 0 ≤ σ ∧
        A (headElem (α := m)) (headElem (α := n)) = (σ : ℂ) ∧
        (∀ j : n, j ≠ headElem (α := n) → A (headElem (α := m)) j = 0) ∧
        (∀ i : m, i ≠ headElem (α := m) → A i (headElem (α := n)) = 0) := by
  unfold SVDBlockReady
  constructor
  · rintro ⟨σ, hσ, h₁₁, h₁₂, h₂₁⟩
    refine ⟨σ, hσ, ?_, ?_, ?_⟩
    · simpa only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, headTailEquiv_symm_apply_inl] using
        congrArg (fun B : Matrix Unit Unit ℂ => B () ()) h₁₁
    · intro j hj
      simpa only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, headTailEquiv_symm_apply_inl,
        headTailEquiv_symm_apply_inr, Matrix.zero_apply] using
        congrArg (fun B : Matrix Unit (SVDTailColIdx n) ℂ => B () ⟨j, hj⟩) h₁₂
    · intro i hi
      simpa only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, headTailEquiv_symm_apply_inl,
        headTailEquiv_symm_apply_inr, Matrix.zero_apply] using
        congrArg (fun B : Matrix (SVDTailRowIdx m) Unit ℂ => B ⟨i, hi⟩ ()) h₂₁
  · rintro ⟨σ, hσ, hhead, hrow, hcol⟩
    refine ⟨σ, hσ, ?_, ?_, ?_⟩
    · apply Matrix.ext
      rintro ⟨⟩ ⟨⟩
      simpa only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, headTailEquiv_symm_apply_inl] using hhead
    · apply Matrix.ext
      rintro ⟨⟩ j
      simpa only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, headTailEquiv_symm_apply_inl,
        headTailEquiv_symm_apply_inr, Matrix.zero_apply] using hrow j j.property
    · apply Matrix.ext
      rintro i ⟨⟩
      simpa only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, headTailEquiv_symm_apply_inl,
        headTailEquiv_symm_apply_inr, Matrix.zero_apply] using hcol i i.property

/-- A matrix with nonempty row and column index types is ready for SVD descent
when its head row and column decouple and the head scalar is real and nonnegative.
The two-sided unitary transformation establishes this slicability condition. -/
def SVDDescentReady
    (m n : Type*) [Fintype m] [LinearOrder m] [Nonempty m]
    [Fintype n] [LinearOrder n] [Nonempty n]
    (A : Matrix m n ℂ) : Prop :=
  SVDBlockReady m n A

/-- Classical decidability of SVD descent readiness for each matrix. -/
noncomputable instance svdDescentReadyDecidable
    (m n : Type*) [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n] :
    DecidablePred (fun A : Matrix m n ℂ => SVDDescentReady m n A) := by
  classical
  intro A
  exact inferInstance

/--
Mathematical oracle for the rectangular SVD step: provide left and right
unitary transformations that put the matrix into head-tail block-ready form.
-/
structure SVDSimilarityOracle
    (m n : Type*) [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n] where
  U : Matrix m n ℂ → Matrix m m ℂ
  V : Matrix m n ℂ → Matrix n n ℂ
  unitary_U : ∀ A, IsUnitaryMatrix (U A)
  unitary_V : ∀ A, IsUnitaryMatrix (V A)
  descentReady : ∀ A, SVDDescentReady m n ((U A)ᴴ * A * (V A))

/--
One-step block-ready oracle for SVD. This is the standard singular-vector
construction packaged at exactly the strength needed by the descent driver:
after a two-sided unitary transform, the active head row and column decouple and
the head scalar is a nonnegative singular value.
-/
structure SVDBlockReadyOracle
    (m n : Type*) [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n] where
  U : Matrix m n ℂ → Matrix m m ℂ
  V : Matrix m n ℂ → Matrix n n ℂ
  unitary_U : ∀ A, IsUnitaryMatrix (U A)
  unitary_V : ∀ A, IsUnitaryMatrix (V A)
  blockReady : ∀ A, SVDBlockReady m n ((U A)ᴴ * A * (V A))

/-- View a block-ready oracle as a descent-ready oracle with the same left and
right unitary factors. -/
noncomputable def svdSimilarityOracleOfBlockReady
    (m n : Type*) [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    (blockOracle : SVDBlockReadyOracle m n) :
    SVDSimilarityOracle m n where
  U := blockOracle.U
  V := blockOracle.V
  unitary_U := blockOracle.unitary_U
  unitary_V := blockOracle.unitary_V
  descentReady := blockOracle.blockReady

/-- Two-sided unitary transformation driven by an SVD oracle. -/
noncomputable def svdTwoSidedUnitaryTransform
    (m n : Type*) [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    (oracle : SVDSimilarityOracle m n) :
    Transformation (Matrix m n ℂ) where
  T :=
    { UV : Matrix m m ℂ × Matrix n n ℂ //
      IsUnitaryMatrix UV.1 ∧ IsUnitaryMatrix UV.2 }
  Goal := SVDDescentReady m n
  apply := fun UV A => UV.1.1ᴴ * A * UV.1.2
  find := fun A _h =>
    ⟨(oracle.U A, oracle.V A), oracle.unitary_U A, oracle.unitary_V A⟩
  find_spec := by
    intro A _h
    exact oracle.descentReady A

/-- Head-tail lower-right-block reduction for an SVD-ready matrix. -/
noncomputable def svdHeadTailReduction
    (m n : Type*) [Fintype m] [LinearOrder m] [Nonempty m]
    [Fintype n] [LinearOrder n] [Nonempty n] :
    ReductionMethod m n (SVDTailRowIdx m) (SVDTailColIdx n) ℂ :=
  SubmatrixMethod
    (headTailEquiv (α := m))
    (headTailEquiv (α := n))
    (SVDDescentReady m n)

/--
SVD strategy core parameterized by a chosen family of two-sided unitary oracles,
one for each pair of nonempty row and column index types.
-/
noncomputable def svd_strategy_core
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        SVDSimilarityOracle m n) :
    RectStrategyCore ℂ where
  RowSliceIdx := fun {m n} fm _ om nm _ _ _ _ => @SVDTailRowIdx m fm om nm
  ColSliceIdx := fun {m n} _ _ _ _ fn _ on nn => @SVDTailColIdx n fn on nn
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
      { transform := svdTwoSidedUnitaryTransform m n (oracle (m := m) (n := n))
        reduction := svdHeadTailReduction m n
        goal_is_sliceable := rfl
        μ := fun _ => min (Fintype.card m) (Fintype.card n)
        μ_slice := fun _ =>
          min (Fintype.card (SVDTailRowIdx m)) (Fintype.card (SVDTailColIdx n))
        μ_mono := by
          intro A t
          simp
        slice_progress := by
          intro A hA
          have hrow :
              Fintype.card (SVDTailRowIdx m) < Fintype.card m :=
            Framework.headTail_card_lt (α := m)
          have hcol :
              Fintype.card (SVDTailColIdx n) < Fintype.card n :=
            Framework.headTail_card_lt (α := n)
          have hmin_row :
              min (Fintype.card (SVDTailRowIdx m)) (Fintype.card (SVDTailColIdx n)) <
                Fintype.card m :=
            lt_of_le_of_lt (Nat.min_le_left _ _) hrow
          have hmin_col :
              min (Fintype.card (SVDTailRowIdx m)) (Fintype.card (SVDTailColIdx n)) <
                Fintype.card n :=
            lt_of_le_of_lt (Nat.min_le_right _ _) hcol
          exact lt_min hmin_row hmin_col }
  μ_eq := by
    intro m n fm dm om nm fn dn on nn A
    rfl
  μ_slice_eq := by
    intro m n fm dm om nm fn dn on nn B
    rfl

end MatDecompFormal.Instances

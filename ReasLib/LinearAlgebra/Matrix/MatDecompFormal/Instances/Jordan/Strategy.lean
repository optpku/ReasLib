/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Reductions.Submatrix
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.DecompositionDriver
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.HeadTail
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Jordan.Details

/-!
# Jordan Strategy Core

The concrete one-step Jordan block isolation is isolated in `JordanStepOracle`.
The strategy itself is the project square descent template.
-/

universe u v

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Abstractions
open MatDecompFormal.Components.Reductions
open MatDecompFormal.Framework

/-- Tail index obtained by removing the distinguished head element. -/
abbrev JordanTailIdx (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] :=
  { i : ι // i ≠ headElem (α := ι) }

/-- Lower-right head-tail slice used by the Jordan descent. -/
noncomputable def jordanTailSlice
    (ι : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι]
    {K : Type u} (A : Matrix ι ι K) :
    Matrix (JordanTailIdx ι) (JordanTailIdx ι) K :=
  A.submatrix
    (fun i : JordanTailIdx ι =>
      (headTailEquiv (α := ι)).symm (Sum.inr i))
    (fun j : JordanTailIdx ι =>
      (headTailEquiv (α := ι)).symm (Sum.inr j))

/--
Readiness predicate: a recursive Jordan theorem for the tail slice can be
lifted to the full matrix, assuming the full matrix characteristic polynomial
splits.
-/
def JordanLiftReady
    (K : Type u) (ι : Type u) [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι K) : Prop :=
  A.charpoly.Splits →
    Jordan_P (SquareUniverse.ofMatrix (jordanTailSlice ι A)) →
      HasJordanMatrix A

/-- Slicability predicate consumed by the square strategy. -/
def JordanDescentReady
    (K : Type u) (ι : Type u) [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι K) : Prop :=
  JordanLiftReady K ι A

/-- Slice selected by an arbitrary block/complement decomposition. -/
noncomputable def jordanBlockSlice
    {K : Type u} {ι : Type u} {β : Type v} {γ : Type u}
    (e : ι ≃ β ⊕ₗ γ) (A : Matrix ι ι K) :
    Matrix γ γ K :=
  (Matrix.reindex e e A).toBlocks₂₂

/--
Block-step payload for Jordan descent.  It records a whole removed block, the
recursive complement, and the block-diagonal equation after reindexing.

This is the interface needed when the algebra removes an entire Jordan block,
split companion block, or primary component at once instead of one head
coordinate.
-/
structure JordanBlockStepReady
    (K : Type u) (ι : Type u) [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (β : Type v) [Fintype β] [DecidableEq β] [LinearOrder β]
    (γ : Type u) [Fintype γ] [DecidableEq γ] [LinearOrder γ]
    (A : Matrix ι ι K) where
  e : ι ≃ β ⊕ₗ γ
  head : Matrix β β K
  head_hasJordan : HasJordanMatrix head
  head_nonempty : Nonempty β
  block_eq :
    Matrix.reindex e e A =
      jordanBlockDiagLex head (jordanBlockSlice e A)

/--
In a block-step state, splitting of the full characteristic polynomial implies
splitting of the recursive complement characteristic polynomial.
-/
theorem jordan_block_tail_splits_of_blockStepReady
    {K : Type u} {ι : Type u} {β : Type v} {γ : Type u} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    [Fintype β] [DecidableEq β] [LinearOrder β]
    [Fintype γ] [DecidableEq γ] [LinearOrder γ]
    {A : Matrix ι ι K}
    (ready : JordanBlockStepReady K ι β γ A)
    (hsplit : A.charpoly.Splits) :
    (jordanBlockSlice ready.e A).charpoly.Splits := by
  classical
  have hcharReindex :
      (Matrix.reindex ready.e ready.e A).charpoly = A.charpoly :=
    Matrix.charpoly_reindex ready.e A
  have hcharBlock :
      (jordanBlockDiagLex ready.head (jordanBlockSlice ready.e A)).charpoly =
        ready.head.charpoly * (jordanBlockSlice ready.e A).charpoly := by
    calc
      (jordanBlockDiagLex ready.head (jordanBlockSlice ready.e A)).charpoly =
          (Matrix.fromBlocks ready.head 0 0 (jordanBlockSlice ready.e A) :
            Matrix (β ⊕ γ) (β ⊕ γ) K).charpoly := by
        simpa [jordanBlockDiagLex] using
          Matrix.charpoly_reindex
            (sumToLexEquiv β γ)
            (Matrix.fromBlocks ready.head 0 0 (jordanBlockSlice ready.e A) :
              Matrix (β ⊕ γ) (β ⊕ γ) K)
      _ = ready.head.charpoly * (jordanBlockSlice ready.e A).charpoly := by
        simp
  have hprod :
      ready.head.charpoly * (jordanBlockSlice ready.e A).charpoly = A.charpoly := by
    rw [← hcharBlock, ← ready.block_eq, hcharReindex]
  have htail_dvd : (jordanBlockSlice ready.e A).charpoly ∣ A.charpoly := by
    refine ⟨ready.head.charpoly, ?_⟩
    rw [mul_comm, hprod]
  exact hsplit.of_dvd (Matrix.charpoly_monic A).ne_zero htail_dvd

/--
A structured block step lifts a recursive Jordan witness on the complement to
a Jordan witness for the full matrix.
-/
theorem jordanLiftReady_of_blockStepReady
    {K : Type u} {ι : Type u} {β : Type v} {γ : Type u} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    [Fintype β] [DecidableEq β] [LinearOrder β]
    [Fintype γ] [DecidableEq γ] [LinearOrder γ]
    {A : Matrix ι ι K}
    (ready : JordanBlockStepReady K ι β γ A)
    (hTail :
      (jordanBlockSlice ready.e A).charpoly.Splits →
        HasJordanMatrix (jordanBlockSlice ready.e A)) :
    A.charpoly.Splits → HasJordanMatrix A := by
  intro hsplit
  have hTailJordan : HasJordanMatrix (jordanBlockSlice ready.e A) :=
    hTail (jordan_block_tail_splits_of_blockStepReady ready hsplit)
  have hBlock :
      HasJordanMatrix (jordanBlockDiagLex ready.head (jordanBlockSlice ready.e A)) :=
    hasJordanMatrix_blockDiag_lex ready.head (jordanBlockSlice ready.e A)
      ready.head_hasJordan
      hTailJordan
  have hReindexed :
      HasJordanMatrix (Matrix.reindex ready.e ready.e A) := by
    rw [ready.block_eq]
    exact hBlock
  have hBack := hasJordanMatrix_reindex_universe (e := ready.e.symm) hReindexed
  simpa [reindex_reindex] using hBack

/-- A block step strictly decreases dimension when the removed block is nonempty. -/
theorem jordan_block_slice_card_lt
    {K : Type u} {ι : Type u} {β : Type v} {γ : Type u} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    [Fintype β] [DecidableEq β] [LinearOrder β]
    [Fintype γ] [DecidableEq γ] [LinearOrder γ]
    {A : Matrix ι ι K}
    (ready : JordanBlockStepReady K ι β γ A) :
    Fintype.card γ < Fintype.card ι := by
  have hcard : Fintype.card ι = Fintype.card (β ⊕ₗ γ) :=
    Fintype.card_congr ready.e
  have hβpos : 0 < Fintype.card β :=
    Fintype.card_pos_iff.mpr ready.head_nonempty
  rw [hcard, Fintype.card_lex, Fintype.card_sum]
  omega

/--
Structured one-step lift payload for the head-tail square driver.

The transformed matrix is, after lexicographic head-tail reindexing, a
one-dimensional Jordan head block plus the recursive tail slice.  The payload
is concrete algebraic data; tail splitting is derived from the block equation.
-/
structure JordanHeadTailBlockReady
    (K : Type u) (ι : Type u) [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι K) where
  head : Matrix Unit Unit K
  block_eq :
    Matrix.reindex (headTailLexEquiv (α := ι)) (headTailLexEquiv (α := ι)) A =
      jordanBlockDiagLex head (jordanTailSlice ι A)

/-- The lower-right block of the lexicographic head-tail reindexing is the
submatrix obtained by deleting the least index from both axes. -/
theorem jordanBlockSlice_headTailLexEquiv
    {K : Type u} {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι K) :
    jordanBlockSlice (headTailLexEquiv (α := ι)) A = jordanTailSlice ι A := by
  ext i j
  change A ((headTailLexEquiv (α := ι)).symm (Sum.inrₗ i))
      ((headTailLexEquiv (α := ι)).symm (Sum.inrₗ j)) =
    A ((headTailEquiv (α := ι)).symm (Sum.inr i))
      ((headTailEquiv (α := ι)).symm (Sum.inr j))
  rw [headTailLexEquiv_symm_apply_inr, headTailLexEquiv_symm_apply_inr,
    headTailEquiv_symm_apply_inr, headTailEquiv_symm_apply_inr]

/-- A scalar head-tail decomposition gives a block step with the same head
matrix and the canonical lexicographic split. -/
noncomputable def JordanHeadTailBlockReady.toBlockStepReady
    {K : Type u} {ι : Type u} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    {A : Matrix ι ι K} (ready : JordanHeadTailBlockReady K ι A) :
    JordanBlockStepReady K ι Unit (JordanTailIdx ι) A where
  e := headTailLexEquiv (α := ι)
  head := ready.head
  head_hasJordan := hasJordanMatrix_of_isJordanMatrix (isJordanMatrix_unit ready.head)
  head_nonempty := ⟨()⟩
  block_eq := by
    rw [jordanBlockSlice_headTailLexEquiv]
    exact ready.block_eq

/--
For a head-tail block diagonal state, splitting of the full characteristic
polynomial implies splitting of the recursive tail characteristic polynomial.
-/
theorem jordan_tail_splits_of_headTailBlockEq
    {K : Type u} {ι : Type u} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    {A : Matrix ι ι K}
    (head : Matrix Unit Unit K)
    (block_eq :
      Matrix.reindex (headTailLexEquiv (α := ι)) (headTailLexEquiv (α := ι)) A =
        jordanBlockDiagLex head (jordanTailSlice ι A))
    (hsplit : A.charpoly.Splits) :
    (jordanTailSlice ι A).charpoly.Splits := by
  let ready : JordanHeadTailBlockReady K ι A := ⟨head, block_eq⟩
  simpa only [JordanHeadTailBlockReady.toBlockStepReady, jordanBlockSlice_headTailLexEquiv] using
    jordan_block_tail_splits_of_blockStepReady ready.toBlockStepReady hsplit

/-- If the full characteristic polynomial splits, a Jordan similarity result
for the tail under its own splitting hypothesis lifts across a scalar head
block to the full matrix. -/
theorem jordanLiftReady_of_headTailBlockReady
    {K : Type u} {ι : Type u} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    {A : Matrix ι ι K}
    (ready : JordanHeadTailBlockReady K ι A) :
    JordanLiftReady K ι A := by
  intro hsplit hTail
  apply jordanLiftReady_of_blockStepReady ready.toBlockStepReady _ hsplit
  simp only [JordanHeadTailBlockReady.toBlockStepReady, jordanBlockSlice_headTailLexEquiv]
  exact fun hTailSplit => hTail hTailSplit

/-- Classical decidability of the Jordan descent readiness predicate. -/
noncomputable instance jordanDescentReadyDecidable
    (K : Type u) (ι : Type u) [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] :
    DecidablePred (JordanDescentReady K ι) := by
  classical
  intro A
  exact inferInstance

/--
One-step Jordan oracle: choose an invertible similarity putting the matrix into
a state from which the recursive tail Jordan theorem lifts to the whole matrix.
-/
structure JordanStepOracle
    (K ι : Type u) [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] where
  P : Matrix ι ι K → Matrix ι ι K
  invertible_P : ∀ A, InvertibleMatrix (P A)
  ready : ∀ A, JordanDescentReady K ι ((P A)⁻¹ * A * (P A))

/--
For each matrix, a structured Jordan step supplies an invertible similarity
and a decomposition of the transformed matrix into a scalar head block and
the lower-right tail after lexicographic head-tail reindexing.
-/
structure JordanStructuredStepOracle
    (K ι : Type u) [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] where
  P : Matrix ι ι K → Matrix ι ι K
  invertible_P : ∀ A, InvertibleMatrix (P A)
  head_tail_ready :
    ∀ A, JordanHeadTailBlockReady K ι ((P A)⁻¹ * A * (P A))

/-- Convert structured head-tail block data to the framework step oracle. -/
noncomputable def JordanStructuredStepOracle.toStepOracle
    {K ι : Type u} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (oracle : JordanStructuredStepOracle K ι) :
    JordanStepOracle K ι where
  P := oracle.P
  invertible_P := oracle.invertible_P
  ready := fun A =>
    jordanLiftReady_of_headTailBlockReady (oracle.head_tail_ready A)

/-- Invertible-similarity transformation driven by a `JordanStepOracle`. -/
noncomputable def jordanSimilarityTransform
    (K ι : Type u) [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (oracle : JordanStepOracle K ι) :
    Transformation (Matrix ι ι K) where
  T := { P : Matrix ι ι K // InvertibleMatrix P }
  Goal := JordanDescentReady K ι
  apply := fun P A => P.1⁻¹ * A * P.1
  find := fun A _h => ⟨oracle.P A, oracle.invertible_P A⟩
  find_spec := by
    intro A _h
    exact oracle.ready A

/-- Head-tail lower-right-block reduction for a Jordan-ready matrix. -/
noncomputable def jordanHeadTailReduction
    (K ι : Type u) [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] :
    ReductionMethod ι ι (JordanTailIdx ι) (JordanTailIdx ι) K :=
  SubmatrixMethod
    (headTailEquiv (α := ι))
    (headTailEquiv (α := ι))
    (JordanDescentReady K ι)

/--
Jordan strategy core parameterized by a family of one-step similarity oracles,
one for each nonempty finite linearly ordered index type.
-/
noncomputable def jordan_strategy_core
    (K : Type u) [Field K]
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        JordanStepOracle K ι) :
    SquareStrategyCore K where
  SliceIdx := fun {ι} fι dι oι nι => @JordanTailIdx ι fι oι nι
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
    exact
      { transform := jordanSimilarityTransform K ι (oracle (ι := ι))
        reduction := jordanHeadTailReduction K ι
        goal_is_sliceable := rfl
        μ := fun _ => Fintype.card ι
        μ_slice := fun _ => Fintype.card (JordanTailIdx ι)
        μ_mono := by
          intro A t
          simp
        slice_progress := by
          intro A hA
          exact MatDecompFormal.Framework.headTail_card_lt (α := ι) }
  μ_eq := by
    intro ι fι dι oι nι A
    rfl
  μ_slice_eq := by
    intro ι fι dι oι nι B
    rfl

end MatDecompFormal.Instances

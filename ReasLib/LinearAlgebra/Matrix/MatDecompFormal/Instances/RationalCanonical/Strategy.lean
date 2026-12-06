/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Reductions.Submatrix
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.DecompositionDriver
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.HeadTail
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.Reindex
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.RationalCanonical.Details

/-!
# Rational Canonical Form Strategy Core

A certified similarity oracle supplies the transformation for square descent,
and deleting the least index strictly decreases the matrix size. If the
least-index reindexing splits off a scalar block, rational-canonical similarity
of the tail slice implies rational-canonical similarity of the full matrix.
-/

universe u v

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Abstractions
open MatDecompFormal.Components.Reductions
open MatDecompFormal.Framework

/-- Tail index obtained by removing the distinguished head element. -/
abbrev RationalCanonicalTailIdx
    (ι : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] :=
  { i : ι // i ≠ headElem (α := ι) }

/-- Lower-right head-tail slice used by the rational-canonical descent. -/
noncomputable def rationalCanonicalTailSlice
    (ι : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι]
    {K : Type v} (A : Matrix ι ι K) :
    Matrix (RationalCanonicalTailIdx ι) (RationalCanonicalTailIdx ι) K :=
  A.submatrix
    (fun i : RationalCanonicalTailIdx ι =>
      (headTailEquiv (α := ι)).symm (Sum.inr i))
    (fun j : RationalCanonicalTailIdx ι =>
      (headTailEquiv (α := ι)).symm (Sum.inr j))

/--
A matrix is lift-ready if similarity of its least-index tail slice to a
rational canonical matrix implies that the full matrix also has such a similarity.
-/
def RationalCanonicalLiftReady
    (K : Type v) (ι : Type u) [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι K) : Prop :=
  HasRationalCanonical (rationalCanonicalTailSlice ι A) →
    HasRationalCanonical A

/-- A matrix is ready for descent when rational-canonical similarity of its
least-index tail slice implies rational-canonical similarity of the full matrix. -/
def RationalCanonicalDescentReady
    (K : Type v) (ι : Type u) [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι K) : Prop :=
  RationalCanonicalLiftReady K ι A

/--
The lower-right block of the lexicographic head-tail reindexing is exactly the
tail slice consumed by the square descent driver.
-/
theorem rationalCanonicalTailSlice_eq_toBlocks₂₂
    {K : Type v} {ι : Type u} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι K) :
    (Matrix.reindex (headTailLexEquiv (α := ι)) (headTailLexEquiv (α := ι)) A).toBlocks₂₂ =
      rationalCanonicalTailSlice ι A := by
  ext i j
  change A ((headTailLexEquiv (α := ι)).symm (Sum.inrₗ i))
        ((headTailLexEquiv (α := ι)).symm (Sum.inrₗ j)) = A ↑i ↑j
  simp

/--
A scalar rational-canonical head block and an equation identifying the entire
least-index reindexing with the block diagonal of that head and the tail slice.
This block equation suffices to lift rational-canonical similarity from the
tail to the full matrix.
-/
structure RationalCanonicalHeadTailBlockReady
    (K : Type v) (ι : Type u) [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι K) where
  head : Matrix Unit Unit K
  head_isRC : IsRationalCanonicalMatrix head
  block_eq :
    Matrix.reindex (headTailLexEquiv (α := ι)) (headTailLexEquiv (α := ι)) A =
      rationalCanonicalBlockDiagLex head (rationalCanonicalTailSlice ι A)

/--
For the current one-index head-tail driver, a block equation with a `Unit`
head block is enough to produce structured readiness: every `Unit × Unit`
head block is the companion block of `X - a`.
-/
def rationalCanonicalHeadTailBlockReady_of_unit_block_eq
    {K : Type v} {ι : Type u} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    {A : Matrix ι ι K}
    (head : Matrix Unit Unit K)
    (block_eq :
      Matrix.reindex (headTailLexEquiv (α := ι)) (headTailLexEquiv (α := ι)) A =
        rationalCanonicalBlockDiagLex head (rationalCanonicalTailSlice ι A)) :
    RationalCanonicalHeadTailBlockReady K ι A where
  head := head
  head_isRC := isRationalCanonicalMatrix_unit head
  block_eq := block_eq

/--
A structured head-tail block decomposition provides the lift predicate required
by the square descent template.
-/
theorem rationalCanonicalLiftReady_of_headTailBlockReady
    {K : Type v} {ι : Type u} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    {A : Matrix ι ι K}
    (ready : RationalCanonicalHeadTailBlockReady K ι A) :
    RationalCanonicalLiftReady K ι A := by
  intro hTail
  have hBlock :
      HasRationalCanonical
        (rationalCanonicalBlockDiagLex ready.head (rationalCanonicalTailSlice ι A)) :=
    hasRationalCanonical_blockDiag_lex ready.head (rationalCanonicalTailSlice ι A)
      (hasRationalCanonical_of_isRationalCanonicalMatrix ready.head_isRC) hTail
  have hReindexed :
      HasRationalCanonical
        (Matrix.reindex (headTailLexEquiv (α := ι)) (headTailLexEquiv (α := ι)) A) := by
    rw [ready.block_eq]
    exact hBlock
  have hBack :=
    hasRationalCanonical_reindex (e := (headTailLexEquiv (α := ι)).symm) hReindexed
  simpa [reindex_reindex] using hBack

/-- The classical decision for rational-canonical descent readiness at each matrix. -/
noncomputable def rationalCanonicalDescentReadyDecidable
    (K : Type v) (ι : Type u) [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] :
    DecidablePred (RationalCanonicalDescentReady K ι) :=
  fun A => Classical.propDecidable (RationalCanonicalDescentReady K ι A)

/--
For each square matrix `A` over `K`, the oracle supplies a change of basis
`P A` and its two-sided inverse `Pinv A`. It certifies that rational-canonical
similarity of the tail slice of `Pinv A * A * P A` lifts to that whole matrix.
-/
structure RationalCanonicalStepOracle
    (K : Type v) (ι : Type u) [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] where
  P : Matrix ι ι K → Matrix ι ι K
  Pinv : Matrix ι ι K → Matrix ι ι K
  inverse_P : ∀ A, HasMatrixInverse (P A) (Pinv A)
  liftReady :
    ∀ A, RationalCanonicalLiftReady K ι ((Pinv A) * A * (P A))

/-- Similarity transform driven by a rational-canonical step oracle. -/
noncomputable def rationalCanonicalSimilarityTransform
    (K : Type v) (ι : Type u) [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (oracle : RationalCanonicalStepOracle K ι) :
    Transformation (Matrix ι ι K) where
  T := { PP : Matrix ι ι K × Matrix ι ι K // HasMatrixInverse PP.1 PP.2 }
  Goal := RationalCanonicalDescentReady K ι
  decGoal := rationalCanonicalDescentReadyDecidable K ι
  apply := fun PP A => PP.1.2 * A * PP.1.1
  find := fun A _h => ⟨(oracle.P A, oracle.Pinv A), oracle.inverse_P A⟩
  find_spec := by
    intro A _h
    exact oracle.liftReady A

/-- Head-tail lower-right-block reduction for a ready matrix. -/
noncomputable def rationalCanonicalHeadTailReduction
    (K : Type v) (ι : Type u) [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] :
    ReductionMethod ι ι
      (RationalCanonicalTailIdx ι) (RationalCanonicalTailIdx ι) K :=
  SubmatrixMethod
    (headTailEquiv (α := ι))
    (headTailEquiv (α := ι))
    (RationalCanonicalDescentReady K ι)

/-- Build the square descent step from a certified similarity oracle for every
nonempty finite linearly ordered index type. Apply the oracle's similarity and
slice away the least index, strictly decreasing the index cardinality. -/
noncomputable def rationalCanonical_strategy_core
    (K : Type v) [Field K]
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        RationalCanonicalStepOracle K ι) :
    SquareStrategyCore K where
  SliceIdx := fun {ι} fι _ oι nι => @RationalCanonicalTailIdx ι fι oι nι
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
      { transform := rationalCanonicalSimilarityTransform K ι (oracle (ι := ι))
        reduction := rationalCanonicalHeadTailReduction K ι
        goal_is_sliceable := rfl
        μ := fun _ => Fintype.card ι
        μ_slice := fun _ => Fintype.card (RationalCanonicalTailIdx ι)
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

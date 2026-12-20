/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Reductions.Submatrix
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.DecompositionDriver
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.HeadTail
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Hessenberg.Details

/-!
# Hessenberg Strategy Core

This file assembles a square descent strategy for Hessenberg reduction by
slicing off the least row and column. A similarity oracle supplies the
conjugation law needed before each slice, which can be established by
column-zeroing and block-shape arguments.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Abstractions
open MatDecompFormal.Components.Reductions
open MatDecompFormal.Framework

/-- Tail index obtained by removing the distinguished head element. -/
abbrev HessenbergTailIdx (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] :=
  { i : ι // i ≠ headElem (α := ι) }

/-- Lower-right head-tail slice used by the Hessenberg descent. -/
noncomputable def hessenbergTailSlice
    (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι]
    {R : Type*} (A : Matrix ι ι R) :
    Matrix (HessenbergTailIdx ι) (HessenbergTailIdx ι) R :=
  A.submatrix
    (fun i : HessenbergTailIdx ι => (headTailEquiv (α := ι)).symm (Sum.inr i))
    (fun j : HessenbergTailIdx ι => (headTailEquiv (α := ι)).symm (Sum.inr j))

/-- The tail slice retains the entry at the corresponding original row and column. -/
theorem hessenbergTailSlice_apply
    (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι]
    {R : Type*} (A : Matrix ι ι R) (i j : HessenbergTailIdx ι) :
    hessenbergTailSlice ι A i j = A (i : ι) (j : ι) := by
  change A ((headTailEquiv (α := ι)).symm (Sum.inr i))
    ((headTailEquiv (α := ι)).symm (Sum.inr j)) = A (i : ι) (j : ι)
  simp only [headTailEquiv_symm_apply_inr]

/-- A matrix is lift-ready if existence of an upper Hessenberg form up to similarity for its
lower-right tail slice implies existence of one for the full matrix. -/
def HessenbergLiftReady
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    {R : Type*} [Semiring R] (A : Matrix ι ι R) : Prop :=
  HasHessenberg (hessenbergTailSlice ι A) → HasHessenberg A

/-- A matrix can be sliced for Hessenberg descent when it satisfies Hessenberg lift readiness. -/
def HessenbergDescentReady
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    {R : Type*} [Semiring R] (A : Matrix ι ι R) : Prop :=
  HessenbergLiftReady ι A

/-- Classical decidability of Hessenberg descent readiness for each square matrix. -/
noncomputable instance hessenbergDescentReadyDecidable
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    {R : Type*} [Semiring R] :
    DecidablePred (fun A : Matrix ι ι R => HessenbergDescentReady ι A) := by
  classical
  intro A
  exact inferInstance

/--
For each square matrix `A`, a similarity oracle supplies a two-sided inverse pair
`P A` and `Pinv A` for which `Pinv A * A * P A` satisfies Hessenberg descent readiness.
-/
structure HessenbergSimilarityOracle
    (R ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    [Semiring R] where
  P : Matrix ι ι R → Matrix ι ι R
  Pinv : Matrix ι ι R → Matrix ι ι R
  inverse_P : ∀ A, HasMatrixInverse (P A) (Pinv A)
  descentReady : ∀ A, HessenbergDescentReady ι ((Pinv A) * A * (P A))

/--
A Hessenberg step oracle assigns each matrix `A` a two-sided inverse pair `P A`
and `Pinv A` such that `Pinv A * A * P A` satisfies Hessenberg lift readiness.
-/
structure HessenbergStepOracle
    (R ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    [Semiring R] where
  P : Matrix ι ι R → Matrix ι ι R
  Pinv : Matrix ι ι R → Matrix ι ι R
  inverse_P : ∀ A, HasMatrixInverse (P A) (Pinv A)
  liftReady : ∀ A, HessenbergLiftReady ι ((Pinv A) * A * (P A))

/-- Convert a Hessenberg step oracle to a similarity oracle using the same inverse pair
and the same lift-readiness implication for each input matrix. -/
noncomputable def hessenbergSimilarityOracleOfStepOracle
    (R ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    [Semiring R] (step : HessenbergStepOracle R ι) :
    HessenbergSimilarityOracle R ι where
  P := step.P
  Pinv := step.Pinv
  inverse_P := step.inverse_P
  descentReady := step.liftReady

/-- Similarity transform driven by a Hessenberg one-step oracle. -/
noncomputable def hessenbergSimilarityTransform
    (R ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    [Semiring R]
    (oracle : HessenbergSimilarityOracle R ι) :
    Transformation (Matrix ι ι R) where
  T := { PP : Matrix ι ι R × Matrix ι ι R // HasMatrixInverse PP.1 PP.2 }
  Goal := HessenbergDescentReady ι
  apply := fun PP A => PP.1.2 * A * PP.1.1
  find := fun A _h => ⟨(oracle.P A, oracle.Pinv A), oracle.inverse_P A⟩
  find_spec := by
    intro A _h
    exact oracle.descentReady A

/-- Head-tail lower-right-block reduction for a Hessenberg-ready matrix. -/
noncomputable def hessenbergHeadTailReduction
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (R : Type*) [Semiring R] :
    ReductionMethod ι ι (HessenbergTailIdx ι) (HessenbergTailIdx ι) R :=
  SubmatrixMethod
    (headTailEquiv (α := ι))
    (headTailEquiv (α := ι))
    (HessenbergDescentReady ι)

/-- Slicing a descent-ready matrix takes the principal submatrix omitting the least index. -/
theorem hessenbergHeadTailReduction_slice
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    {R : Type*} [Semiring R] (A : Matrix ι ι R) (h : HessenbergDescentReady ι A) :
    (hessenbergHeadTailReduction ι R).slice A h = hessenbergTailSlice ι A := rfl

/-- For a family of similarity oracles, assemble square Hessenberg descent over a semiring
by conjugation followed by slicing off the least index, with cardinality as the measure. -/
noncomputable def hessenberg_strategy_core
    {R : Type u} [Semiring R]
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        HessenbergSimilarityOracle R ι) :
    SquareStrategyCore R where
  SliceIdx := fun {ι} fι _ oι nι => @HessenbergTailIdx ι fι oι nι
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
      { transform := hessenbergSimilarityTransform R ι (oracle (ι := ι))
        reduction := hessenbergHeadTailReduction ι R
        goal_is_sliceable := rfl
        μ := fun _ => Fintype.card ι
        μ_slice := fun _ => Fintype.card (HessenbergTailIdx ι)
        μ_mono := by
          intro A t
          simp
        slice_progress := by
          intro A hA
          exact headTail_card_lt (α := ι) }
  μ_eq := by
    intro ι fι dι oι nι A
    rfl
  μ_slice_eq := by
    intro ι fι dι oι nι B
    rfl

end MatDecompFormal.Instances

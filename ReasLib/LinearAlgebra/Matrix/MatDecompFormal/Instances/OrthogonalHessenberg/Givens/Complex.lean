/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.OrthogonalHessenberg.Concrete
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.QR.Givens

/-!
# Complex Givens Unitary Hessenberg Step

This file builds the boundary-column one-step oracle from deterministic
two-coordinate complex Givens rotations and then feeds it to the existing
boundary-column Hessenberg descent driver.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

/-- Place the protected column at the least column index of a square matrix, with all other columns zero. -/
noncomputable def givensBoundaryColumnMatrix
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℂ) :
    Matrix x_sub.1.ι x_sub.1.ι ℂ := by
  -- Local instance justification (proof-local temporary data):
  -- Positive boundary cardinality supplies the nonemptiness required to select the least index.
  letI : Nonempty x_sub.1.ι := posHessenbergBoundaryUniverse_nonempty x_sub
  exact fun i j => if j = headElem (α := x_sub.1.ι) then x_sub.1.c i () else 0

/-- The left multiplier of the full complex Givens sweep of the embedded boundary column. -/
noncomputable def givensBoundarySweepH
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℂ) :
    Matrix x_sub.1.ι x_sub.1.ι ℂ := by
  -- Local instance justification (proof-local temporary data):
  -- Positive boundary cardinality supplies the nonemptiness required to enumerate the tail of the index type.
  letI : Nonempty x_sub.1.ι := posHessenbergBoundaryUniverse_nonempty x_sub
  exact complexGivensSweepQ (qrGivensTailList x_sub.1.ι)
    (givensBoundaryColumnMatrix x_sub)

/-- The right factor of the boundary similarity is the adjoint of the sweep multiplier. -/
noncomputable def givensBoundaryStepQ
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℂ) :
    Matrix x_sub.1.ι x_sub.1.ι ℂ :=
  (givensBoundarySweepH x_sub)ᴴ

/-- The complex Givens boundary step matrix is unitary. -/
theorem givens_boundary_step_unitary
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℂ) :
    IsUnitaryMatrix (givensBoundaryStepQ x_sub) := by
  -- Local instance justification (proof-local temporary data):
  -- Positive boundary cardinality supplies the nonemptiness required to form the dependent sweep and tail list.
  letI : Nonempty x_sub.1.ι := posHessenbergBoundaryUniverse_nonempty x_sub
  exact isUnitaryMatrix_conjTranspose
    (complexGivensSweepQ_unitary
      (qrGivensTailList x_sub.1.ι)
      (givensBoundaryColumnMatrix x_sub))

/-- The swept square boundary embedding has zero least-column entries away from the least row. -/
lemma givensBoundarySweep_column_zero
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℂ)
    (i : x_sub.1.ι)
    (hi :
      -- Local instance justification (proof-local temporary data):
      -- Positive boundary cardinality gives the nonemptiness required by the least index.
      letI : Nonempty x_sub.1.ι := posHessenbergBoundaryUniverse_nonempty x_sub
      i ≠ headElem (α := x_sub.1.ι)) :
    -- Local instance justification (proof-local temporary data):
    -- Positive boundary cardinality gives the nonemptiness required by the least column index.
    letI : Nonempty x_sub.1.ι := posHessenbergBoundaryUniverse_nonempty x_sub
    (givensBoundarySweepH x_sub * givensBoundaryColumnMatrix x_sub)
        i (headElem (α := x_sub.1.ι)) = 0 := by
  classical
  -- Local instance justification (proof-local temporary data):
  -- Positive boundary cardinality supplies the nonemptiness required to form the dependent tail index.
  letI : Nonempty x_sub.1.ι := posHessenbergBoundaryUniverse_nonempty x_sub
  let k : QRTailIdx x_sub.1.ι := ⟨i, hi⟩
  have hready :
      QRReady x_sub.1.ι
        (givensBoundarySweepH x_sub * givensBoundaryColumnMatrix x_sub) := by
    simpa [givensBoundarySweepH] using
      complexGivensSweep_ready (givensBoundaryColumnMatrix x_sub)
  have hentry :
      (Matrix.reindex (headTailEquiv (α := x_sub.1.ι))
          (headTailEquiv (α := x_sub.1.ι))
          (givensBoundarySweepH x_sub * givensBoundaryColumnMatrix x_sub)).toBlocks₂₁
          k () = 0 := by
    simpa [QRReady] using congrFun (congrFun hready k) ()
  simpa [Matrix.toBlocks₂₁, Matrix.reindex_apply, k] using hentry

/-- The sweep multiplier zeros the protected boundary column away from the least row. -/
lemma givensBoundarySweep_mul_column_zero
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℂ)
    (i : x_sub.1.ι)
    (hi :
      -- Local instance justification (proof-local temporary data):
      -- Positive boundary cardinality gives the nonemptiness required by the least index.
      letI : Nonempty x_sub.1.ι := posHessenbergBoundaryUniverse_nonempty x_sub
      i ≠ headElem (α := x_sub.1.ι)) :
    (givensBoundarySweepH x_sub * x_sub.1.c) i () = 0 := by
  classical
  have hentry := givensBoundarySweep_column_zero x_sub i hi
  simpa [Matrix.mul_apply, givensBoundaryColumnMatrix] using hentry

/-- For a positive-dimensional complex Hessenberg boundary object, the complex
Givens sweep makes the protected column vanish away from the least index. -/
theorem givens_boundary_step_ready
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℂ) :
    HessenbergBoundaryReady
      (unitaryHessenbergBoundarySimilarityObject
        (x_sub : HessenbergBoundaryUniverse.{u} ℂ)
        (givensBoundaryStepQ x_sub)) := by
  classical
  intro _hne i hi
  change ((givensBoundaryStepQ x_sub)ᴴ * x_sub.1.c) i () = 0
  rw [givensBoundaryStepQ, Matrix.conjTranspose_conjTranspose]
  exact givensBoundarySweep_mul_column_zero x_sub i hi

/-- The boundary step matrix is an ordered product of normalized embedded complex Givens rotations. -/
theorem givensBoundaryStepQ_isProductOfComplexGivensMatrix
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℂ) :
    IsProductOf
      (IsComplexGivensMatrix (hne := posHessenbergBoundaryUniverse_nonempty x_sub))
      (givensBoundaryStepQ x_sub) := by
  -- Local instance justification (proof-local temporary data):
  -- Positive boundary cardinality supplies the nonemptiness required to form the adjoint sweep factors.
  letI : Nonempty x_sub.1.ι := posHessenbergBoundaryUniverse_nonempty x_sub
  refine
    ⟨complexGivensSweepAdjointSteps
      (qrGivensTailList x_sub.1.ι)
      (givensBoundaryColumnMatrix x_sub), ?_, ?_⟩
  · exact complexGivensSweepAdjointSteps_all
      (qrGivensTailList x_sub.1.ι)
      (givensBoundaryColumnMatrix x_sub)
  · simpa [givensBoundaryStepQ, givensBoundarySweepH] using
      complexGivensSweepAdjointSteps_product
        (qrGivensTailList x_sub.1.ι)
        (givensBoundaryColumnMatrix x_sub)

/-- The complex Givens oracle supplies a unitary boundary similarity that zeros the
protected column below its least row. -/
noncomputable def givensUnitaryBoundaryStepOracle :
    UnitaryHessenbergBoundaryStepOracle.{u} where
  Q := givensBoundaryStepQ
  unitary_Q := givens_boundary_step_unitary
  ready := givens_boundary_step_ready

/-- Every complex square matrix on a finite linearly ordered index type with decidable equality
admits a unitary Hessenberg decomposition via the complex Givens boundary oracle. -/
theorem exists_unitary_hessenberg_reduction_givens
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) :
    HasUnitaryHessenberg A :=
  exists_unitary_hessenberg_reduction givensUnitaryBoundaryStepOracle A

/--
Certifies a unitary Hessenberg decomposition of `A` and, for every positive-dimensional
complex Hessenberg boundary object, a factorization of its boundary step matrix
as an ordered product of normalized embedded two-coordinate complex Givens rotations.
The boundary object quantifier is independent of A.
-/
structure ComplexGivensHessenbergStepTrace
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) : Prop where
  decomposition : HasUnitaryHessenberg A
  boundaryStepProduct :
    ∀ x_sub : PosHessenbergBoundaryUniverse.{u} ℂ,
      IsProductOf
        (IsComplexGivensMatrix (hne := posHessenbergBoundaryUniverse_nonempty x_sub))
        (givensBoundaryStepQ x_sub)

/--
Constructs the complex Givens certificate for `A`, giving a unitary Hessenberg
decomposition and a Givens factorization for the step matrix of every
positive-dimensional complex Hessenberg boundary object.
-/
def exists_unitary_hessenberg_reduction_givens_with_boundary_step_trace
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) :
    ComplexGivensHessenbergStepTrace A := by
  exact
    { decomposition := exists_unitary_hessenberg_reduction_givens A
      boundaryStepProduct := fun x_sub =>
        givensBoundaryStepQ_isProductOfComplexGivensMatrix x_sub }

/--
The complex Givens boundary route gives a tagged witness of the final unitary
Hessenberg decomposition of A.
-/
theorem exists_unitary_hessenberg_reduction_givens_with_witness_trace
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) :
    UnitaryHessenbergTrace "complex-givens-boundary" A :=
  witnessData_of_hasUnitaryHessenberg
    "complex-givens-boundary"
    (exists_unitary_hessenberg_reduction_givens_with_boundary_step_trace A).decomposition

end MatDecompFormal.Instances

/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Tridiagonalization.Boundary
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.OrthogonalHessenberg.Concrete
import ReasLib.Analysis.Matrix.OrthonormalBasis
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Concrete Tridiagonalization Step

The step matrix comes from a Gram-Schmidt orthonormal basis whose input at the
least index is the unit vector `q₀` from the boundary column and whose input at
every other index is `A q₀`. Its adjoint clears the boundary column away from the
least index, and Gram-Schmidt triangularity gives the required first-column zeros
in the conjugated matrix.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix
open InnerProductSpace
open MatDecompFormal.Framework

/-- The bottom element of a nonempty finite linear order is its least index. -/
private noncomputable abbrev tridiagonalizationOrderBot
    (ι : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] :
    OrderBot ι where
  bot := headElem (α := ι)
  bot_le := headElem_le (α := ι)

/-- Finite initial intervals with the least index as bottom. -/
private noncomputable abbrev tridiagonalizationInitialIntervals
    (ι : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] :
    LocallyFiniteOrderBot ι :=
  @LocallyFiniteOrder.toLocallyFiniteOrderBot ι _ Fintype.toLocallyFiniteOrder
    (tridiagonalizationOrderBot ι)

/--
First vector used by the concrete step.

When the protected boundary column is nonzero, this is its normalized vector;
otherwise it falls back to the standard head basis vector.
-/
noncomputable def tridiagonalizationFirstVec
    {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (c : Matrix ι Unit ℂ) : EuclideanSpace ℂ ι := by
  classical
  exact
    if hc : c = 0 then
      EuclideanSpace.basisFun ι ℂ (headElem (α := ι))
    else
      normalizedBoundaryColumn c hc

/-- The initial vector has norm one for every boundary column `c`. -/
lemma tridiagonalizationFirstVec_norm
    {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (c : Matrix ι Unit ℂ) :
    ‖tridiagonalizationFirstVec c‖ = 1 := by
  classical
  unfold tridiagonalizationFirstVec
  by_cases hc : c = 0
  · simp [hc]
  · simp [hc, normalizedBoundaryColumn_norm c hc]

/-- The Gram-Schmidt input is the initial vector `q₀` at the least index and
the matrix image `A q₀` at every other index. -/
noncomputable def tridiagonalizationGramSchmidtInput
    {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) (c : Matrix ι Unit ℂ) :
    ι → EuclideanSpace ℂ ι := by
  classical
  exact fun i =>
    if i = headElem (α := ι) then
      tridiagonalizationFirstVec c
    else
      WithLp.toLp 2 (A *ᵥ (tridiagonalizationFirstVec c).ofLp)

/-- The orthonormal basis obtained by Gram-Schmidt from the ordered input
for the matrix `A` and boundary column `c`. -/
noncomputable def tridiagonalizationStepBasis
    {ι : Type u} [Fintype ι] [LinearOrder ι] [hne : Nonempty ι]
    (A : Matrix ι ι ℂ) (c : Matrix ι Unit ℂ) :
    OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) :=
  @InnerProductSpace.gramSchmidtOrthonormalBasis
    ℂ (EuclideanSpace ℂ ι) _ _ _ ι _ (tridiagonalizationInitialIntervals ι)
    _ _ (by simp) (tridiagonalizationGramSchmidtInput A c)

/-- At the least index, the Gram-Schmidt basis vector equals the initial vector
from the boundary column `c`. -/
lemma tridiagonalizationStepBasis_head
    {ι : Type u} [Fintype ι] [LinearOrder ι] [hne : Nonempty ι]
    (A : Matrix ι ι ℂ) (c : Matrix ι Unit ℂ) :
    tridiagonalizationStepBasis A c (headElem (α := ι)) =
      tridiagonalizationFirstVec c := by
  classical
  let f : ι → EuclideanSpace ℂ ι := tridiagonalizationGramSchmidtInput A c
  have hf : f (headElem (α := ι)) = tridiagonalizationFirstVec c := by
    simp [f, tridiagonalizationGramSchmidtInput]
  have hgs :
      @InnerProductSpace.gramSchmidt ℂ (EuclideanSpace ℂ ι) _ _ _ ι _
        (tridiagonalizationInitialIntervals ι) f (headElem (α := ι)) =
      tridiagonalizationFirstVec c :=
    (@InnerProductSpace.gramSchmidt_bot ℂ (EuclideanSpace ℂ ι) _ _ _ ι _
      Fintype.toLocallyFiniteOrder (tridiagonalizationOrderBot ι) f).trans hf
  have hfirst_ne : tridiagonalizationFirstVec c ≠ 0 := by
    intro hzero
    have hnorm := congrArg norm hzero
    rw [tridiagonalizationFirstVec_norm c] at hnorm
    norm_num at hnorm
  have hnormed_ne :
      @InnerProductSpace.gramSchmidtNormed ℂ (EuclideanSpace ℂ ι) _ _ _ ι _
        (tridiagonalizationInitialIntervals ι) f (headElem (α := ι)) ≠ 0 := by
    simp [InnerProductSpace.gramSchmidtNormed, hgs, hfirst_ne,
      tridiagonalizationFirstVec_norm c]
  have happly := @InnerProductSpace.gramSchmidtOrthonormalBasis_apply
    ℂ (EuclideanSpace ℂ ι) _ _ _ ι _ (tridiagonalizationInitialIntervals ι)
    _ _ (by simp) f (headElem (α := ι)) hnormed_ne
  unfold tridiagonalizationStepBasis
  rw [happly, InnerProductSpace.gramSchmidtNormed, hgs]
  simp [tridiagonalizationFirstVec_norm c]

/-- The concrete step factor for a positive-dimensional matrix-column pair
has the Gram-Schmidt basis vectors as its columns. -/
noncomputable def tridiagonalizationConcreteStepQ
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℂ) :
    Matrix x_sub.1.ι x_sub.1.ι ℂ :=
  matrixOfOrthonormalBasis
    (tridiagonalizationStepBasis (hne := posHessenbergBoundaryUniverse_nonempty x_sub)
      x_sub.1.A x_sub.1.c)

/-- The concrete factor for every positive-dimensional matrix-column pair is unitary. -/
lemma tridiagonalizationConcreteStepQ_unitary
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℂ) :
    IsUnitaryMatrix (tridiagonalizationConcreteStepQ x_sub) :=
  matrixOfOrthonormalBasis_unitary
    (tridiagonalizationStepBasis (hne := posHessenbergBoundaryUniverse_nonempty x_sub)
      x_sub.1.A x_sub.1.c)

/-- Applying the adjoint of the step factor to the boundary column gives
zero at every index of positive rank. -/
lemma tridiagonalizationConcreteStepQ_ready_boundary
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℂ) :
    ∀ i : x_sub.1.ι, 0 < finiteOrderRank x_sub.1.ι i →
      ((tridiagonalizationConcreteStepQ x_sub)ᴴ * x_sub.1.c) i () = 0 := by
  classical
  have hne := posHessenbergBoundaryUniverse_nonempty x_sub
  let head := @headElem x_sub.1.ι _ _ hne
  intro i hi
  by_cases hc : x_sub.1.c = 0
  · simp [tridiagonalizationConcreteStepQ, hc]
  · let b : OrthonormalBasis x_sub.1.ι ℂ (EuclideanSpace ℂ x_sub.1.ι) :=
      tridiagonalizationStepBasis (hne := hne) x_sub.1.A x_sub.1.c
    let Q : Matrix x_sub.1.ι x_sub.1.ι ℂ := matrixOfOrthonormalBasis b
    let v : EuclideanSpace ℂ x_sub.1.ι := boundaryColumnVec x_sub.1.c
    have hbhead : b head =
        normalizedBoundaryColumn x_sub.1.c hc := by
      simpa [b, tridiagonalizationFirstVec, hc] using
        tridiagonalizationStepBasis_head (hne := hne) x_sub.1.A x_sub.1.c
    have hneNorm : ‖v‖ ≠ 0 := by
      simpa [v] using boundaryColumnVec_ne_zero hc
    have hvec : v = (‖v‖ : ℂ) • b head := by
      calc
        v = (‖v‖ : ℂ) • (((‖v‖ : ℂ)⁻¹) • v) := by
          rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hneNorm), one_smul]
        _ = (‖v‖ : ℂ) • b head := by
          rw [hbhead]
          simp [normalizedBoundaryColumn, v]
    have hvec_ofLp :
        v.ofLp = (‖v‖ : ℂ) • (b head).ofLp := by
      exact congrArg WithLp.ofLp hvec
    have hmul :
        Qᴴ *ᵥ v.ofLp =
          (‖v‖ : ℂ) •
            (Pi.single head (1 : ℂ) :
              x_sub.1.ι → ℂ) := by
      calc
        Qᴴ *ᵥ v.ofLp =
            Qᴴ *ᵥ ((‖v‖ : ℂ) • (b head).ofLp) := by
              rw [hvec_ofLp]
        _ = (‖v‖ : ℂ) •
            (Qᴴ *ᵥ (b head).ofLp) := by
              rw [mulVec_smul]
        _ = (‖v‖ : ℂ) •
            (Pi.single head (1 : ℂ) :
              x_sub.1.ι → ℂ) := by
              simpa [Q] using
                congrArg ((‖v‖ : ℂ) • ·)
                  (conjTranspose_matrixOfOrthonormalBasis_mulVec b
                    head)
    have hne_head : i ≠ head :=
      @ne_headElem_of_finiteOrderRank_pos x_sub.1.ι _ _ hne i hi
    have hentry := congrFun hmul i
    have hzero :
        (Qᴴ *ᵥ v.ofLp) i = 0 := by
      simpa [hne_head] using hentry
    exact hzero

private lemma exists_between_head_and_tail_of_tail_rank_pos
    {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    [Fintype (TridiagonalTailIdx ι)]
    (i : TridiagonalTailIdx ι)
    (hi : 0 < finiteOrderRank (TridiagonalTailIdx ι) i) :
    ∃ j : ι, headElem (α := ι) < j ∧ j < (i : ι) := by
  unfold finiteOrderRank at hi
  rw [Fintype.card_pos_iff] at hi
  rcases hi with ⟨j⟩
  exact ⟨j.1.1,
    lt_of_le_of_ne (headElem_le (α := ι) j.1.1) j.1.2.symm,
    j.2⟩

private lemma tridiagonalizationStepBasis_inner_A_firstVec_zero_of_tail_rank_pos
    {ι : Type u} [Fintype ι] [LinearOrder ι] [hne : Nonempty ι]
    (A : Matrix ι ι ℂ) (c : Matrix ι Unit ℂ)
    (i : TridiagonalTailIdx ι)
    (hi : 0 < finiteOrderRank (TridiagonalTailIdx ι) i) :
    ⟪tridiagonalizationStepBasis A c i,
      WithLp.toLp 2 (A *ᵥ (tridiagonalizationFirstVec c).ofLp)⟫_ℂ = 0 := by
  classical
  let f : ι → EuclideanSpace ℂ ι := tridiagonalizationGramSchmidtInput A c
  have hbetween := exists_between_head_and_tail_of_tail_rank_pos i hi
  rcases hbetween with ⟨j, hheadj, hji⟩
  have hfj :
      f j = WithLp.toLp 2 (A *ᵥ (tridiagonalizationFirstVec c).ofLp) := by
    simp [f, tridiagonalizationGramSchmidtInput,
      ne_of_gt hheadj]
  have htri :
      ⟪tridiagonalizationStepBasis A c i, f j⟫_ℂ = 0 := by
    simpa [tridiagonalizationStepBasis, f] using
      (@InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular
        ℂ (EuclideanSpace ℂ ι) _ _ _ ι _ (tridiagonalizationInitialIntervals ι)
        _ _ (by simp) f j (i : ι) hji)
  simpa [hfj] using htri

/-- For a positive-dimensional matrix-column pair, the conjugated matrix has
zero entries in its first column below the first tail coordinate. -/
lemma tridiagonalizationConcreteStepQ_ready_matrix
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℂ)
    (hne : Nonempty x_sub.1.ι) :
    @TridiagonalizationReady x_sub.1.ι _ _ hne
      ((tridiagonalizationConcreteStepQ x_sub)ᴴ * x_sub.1.A *
        tridiagonalizationConcreteStepQ x_sub) := by
  intro i hi
  let head := @headElem x_sub.1.ι _ _ hne
  let split := @headTailEquiv x_sub.1.ι _ _ hne
  let q₀ := @tridiagonalizationFirstVec x_sub.1.ι _ _ hne x_sub.1.c
  let b : OrthonormalBasis x_sub.1.ι ℂ (EuclideanSpace ℂ x_sub.1.ι) :=
    tridiagonalizationStepBasis (hne := hne) x_sub.1.A x_sub.1.c
  let Q : Matrix x_sub.1.ι x_sub.1.ι ℂ := matrixOfOrthonormalBasis b
  have hQeq : tridiagonalizationConcreteStepQ x_sub = Q := by
    rfl
  have hhead_col :
      Q *ᵥ (Pi.single head (1 : ℂ) :
          x_sub.1.ι → ℂ) =
        q₀.ofLp := by
    rw [matrixOfOrthonormalBasis_mulVec_single]
    exact congrArg WithLp.ofLp (tridiagonalizationStepBasis_head (hne := hne) x_sub.1.A x_sub.1.c)
  have hentry :
      ((Qᴴ * x_sub.1.A * Q)
          (split.symm (Sum.inr i))
          (split.symm (Sum.inl ()))) =
        (Qᴴ *ᵥ
          (x_sub.1.A *ᵥ q₀.ofLp))
          (split.symm (Sum.inr i)) := by
    have hvec := congrFun
      (Matrix.mulVec_mulVec
        (Pi.single head (1 : ℂ) :
          x_sub.1.ι → ℂ)
        (Qᴴ * x_sub.1.A) Q) (split.symm (Sum.inr i))
    rw [hhead_col] at hvec
    simpa [Matrix.mulVec_single, Matrix.mul_assoc, head, split] using hvec.symm
  have hcoord :
      (Qᴴ *ᵥ
          (x_sub.1.A *ᵥ q₀.ofLp))
          (split.symm (Sum.inr i)) = 0 := by
    have hinner :
        ⟪b i,
          WithLp.toLp 2
            (x_sub.1.A *ᵥ q₀.ofLp)⟫_ℂ = 0 := by
      simpa [b] using
        tridiagonalizationStepBasis_inner_A_firstVec_zero_of_tail_rank_pos
          (hne := hne) x_sub.1.A x_sub.1.c i hi
    rw [show
        (Qᴴ *ᵥ
            (x_sub.1.A *ᵥ q₀.ofLp))
            (split.symm (Sum.inr i)) =
          ⟪b i,
            WithLp.toLp 2
              (x_sub.1.A *ᵥ q₀.ofLp)⟫_ℂ by
      simpa [Q, split] using
        (conjTranspose_matrixOfOrthonormalBasis_mulVec_apply b
        (WithLp.toLp 2
          (x_sub.1.A *ᵥ q₀.ofLp))
        i)]
    exact hinner
  simpa [TridiagonalizationReady, tridiagonalHeadTailMatrix, Matrix.toBlocks₂₁,
    Matrix.reindex_apply, split, hQeq] using hentry.trans hcoord

/-- The Gram-Schmidt boundary step supplies a unitary factor, first-column
readiness for the conjugated matrix, and head support for the transformed boundary column. -/
noncomputable def tridiagonalizationBoundaryStepOracle :
    TridiagonalizationBoundaryStepOracle.{u} where
  Q := tridiagonalizationConcreteStepQ
  unitary_Q := tridiagonalizationConcreteStepQ_unitary
  ready_matrix := tridiagonalizationConcreteStepQ_ready_matrix
  ready_boundary := tridiagonalizationConcreteStepQ_ready_boundary

end MatDecompFormal.Instances

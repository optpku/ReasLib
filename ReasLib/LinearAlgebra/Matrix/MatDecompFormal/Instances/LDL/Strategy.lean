/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Reductions.HeadSchur
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.LDL.Details
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Properties.Reindex
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.DecompositionDriver
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.HeadTail
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.Reindex
import Mathlib.Data.Fintype.Order
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# LDL Schur-complement strategy

This file uses a genuine head-tail Schur-complement strategy core for an LDL
decomposition. The proof-side lift is the recursive Schur-complement
reconstruction `ldlHeadTailSchurLift`, while the base case is handled internally
by an empty-index witness.
-/

namespace MatDecompFormal.Instances

open Matrix hiding IsLowerTriangular IsUpperTriangular
open MatDecompFormal.Abstractions
open MatDecompFormal.Components.Properties
open MatDecompFormal.Framework

open scoped ComplexOrder

section Presentation

variable {ι R : Type*}

/-- The descent predicate for LDL: `LDL_P x` holds when `x.A` being positive definite implies
it admits an LDL decomposition. -/
def LDL_P {R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    (x : SquareUniverse R) : Prop :=
  x.A.PosDef → HasLDLDecomposition x.A

section RecursiveHelpers

variable [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]

omit [DecidableEq ι] in
/-- The singleton block at the least index of a positive definite matrix is positive definite. -/
lemma ldlHeadBlock_posDef
    {R : Type*} [RCLike R] [TrivialStar R]
    (A : Matrix ι ι R) (hPos : A.PosDef) :
    (headTailMatrix ι A).toBlocks₁₁.PosDef := by
  let Aplain := headTailMatrix ι A
  have hhead : 0 < A (headElem (α := ι)) (headElem (α := ι)) := hPos.diag_pos
  have hdiag :
      Aplain.toBlocks₁₁ = diagonal (fun _ : Unit => A (headElem (α := ι)) (headElem (α := ι))) := by
    ext i j
    cases i
    cases j
    simp [Aplain, headTailMatrix, Matrix.toBlocks₁₁, Matrix.reindex_apply]
  rw [hdiag]
  exact Matrix.PosDef.diagonal (fun _ => by simpa using hhead)

omit [DecidableEq ι] in
/-- Over a field, the scalar inverse at the least index agrees with the matrix inverse of
the singleton head block. -/
lemma ldlHeadInv_eq_inv
    {R : Type*} [Field R]
    (A : Matrix ι ι R) :
    headPivotInv ι A = (headTailMatrix ι A).toBlocks₁₁⁻¹ := by
  let A11 := (headTailMatrix ι A).toBlocks₁₁
  rw [Matrix.inv_subsingleton A11]
  ext i j
  cases i
  cases j
  simp [A11, headPivotInv, headTailMatrix, Matrix.toBlocks₁₁, Matrix.reindex_apply,
    Ring.inverse_eq_inv]

omit [DecidableEq ι] in
private lemma ldlHeadTailPlain_fromBlocks
    {R : Type*} [RCLike R] [TrivialStar R]
    (A : Matrix ι ι R)
    (hHermA : A.IsHermitian) :
    let Aplain := headTailMatrix ι A
    fromBlocks Aplain.toBlocks₁₁ Aplain.toBlocks₁₂ Aplain.toBlocks₁₂ᵀ
      Aplain.toBlocks₂₂ = Aplain := by
  classical
  intro Aplain
  have hHerm : Aplain.IsHermitian := by
    simpa [Aplain, headTailMatrix] using
      hHermA.submatrix ((headTailEquiv (α := ι)).symm)
  have h21 : Aplain.toBlocks₂₁ = Aplain.toBlocks₁₂ᵀ := by
    ext i j
    have hEq := congrArg (fun M => M (Sum.inr i) (Sum.inl j)) hHerm.eq
    simpa [Aplain, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] using hEq.symm
  calc
    fromBlocks Aplain.toBlocks₁₁ Aplain.toBlocks₁₂ Aplain.toBlocks₁₂ᵀ Aplain.toBlocks₂₂
        = fromBlocks Aplain.toBlocks₁₁ Aplain.toBlocks₁₂ Aplain.toBlocks₂₁
            Aplain.toBlocks₂₂ := by rw [h21]
    _ = Aplain := fromBlocks_toBlocks Aplain

omit [DecidableEq ι] in
private lemma ldlSchurSlice_posSemidef
    {R : Type*} [RCLike R] [TrivialStar R]
    (A : Matrix ι ι R) (hPos : A.PosDef) :
    (headSchurSlice ι A).PosSemidef := by
  classical
  let Aplain : Matrix (Unit ⊕ TailIdx ι) (Unit ⊕ TailIdx ι) R :=
    headTailMatrix ι A
  let A11 : Matrix Unit Unit R := Aplain.toBlocks₁₁
  let B : Matrix Unit (TailIdx ι) R := Aplain.toBlocks₁₂
  let D : Matrix (TailIdx ι) (TailIdx ι) R := Aplain.toBlocks₂₂
  have hAplainPos : Aplain.PosDef := hPos.submatrix (headTailEquiv (α := ι)).symm.injective
  have hA11Pos : A11.PosDef := ldlHeadBlock_posDef A hPos
  let pivotInv : Invertible A11 := hA11Pos.isUnit.invertible
  have hInv : headPivotInv ι A = A11⁻¹ := by
    simpa [A11, Aplain] using ldlHeadInv_eq_inv A
  have hFrom : fromBlocks A11 B Bᴴ D = Aplain := by
    simpa [A11, B, D, Aplain, Matrix.conjTranspose_eq_transpose_of_trivial] using
      ldlHeadTailPlain_fromBlocks A hPos.1
  have h21 : Aplain.toBlocks₂₁ = Bᴴ := by
    ext i j
    have hEq := congrArg (fun M => M (Sum.inr i) (Sum.inl j)) hAplainPos.1.eq
    simpa [Aplain, B, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hEq.symm
  have hFull : (fromBlocks A11 B Bᴴ D).PosSemidef := by
    rw [hFrom]
    exact hAplainPos.posSemidef
  have hSchur : (D - Bᴴ * A11⁻¹ * B).PosSemidef :=
    (@Matrix.PosDef.fromBlocks₁₁ _ _ _ inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance A11 B D hA11Pos pivotInv).1 hFull
  rw [← h21] at hSchur
  simpa [headSchurSlice, headLowerFactor, headTailMatrix, Aplain, A11, B, D, hInv,
    Matrix.conjTranspose_eq_transpose_of_trivial, mul_assoc] using hSchur

private lemma ldlSchurSlice_dotProduct_pos
    {R : Type*} [RCLike R] [TrivialStar R]
    (A : Matrix ι ι R) (hPos : A.PosDef)
    {y : TailIdx ι → R} (hy : y ≠ 0) :
    0 < star y ⬝ᵥ (headSchurSlice ι A *ᵥ y) := by
  classical
  let Aplain : Matrix (Unit ⊕ TailIdx ι) (Unit ⊕ TailIdx ι) R :=
    headTailMatrix ι A
  let A11 : Matrix Unit Unit R := Aplain.toBlocks₁₁
  let B : Matrix Unit (TailIdx ι) R := Aplain.toBlocks₁₂
  let D : Matrix (TailIdx ι) (TailIdx ι) R := Aplain.toBlocks₂₂
  have hAplainPos : Aplain.PosDef := hPos.submatrix (headTailEquiv (α := ι)).symm.injective
  have hA11Pos : A11.PosDef := ldlHeadBlock_posDef A hPos
  let pivotInv : Invertible A11 := hA11Pos.isUnit.invertible
  have hInv : headPivotInv ι A = A11⁻¹ := by
    simpa [A11, Aplain] using ldlHeadInv_eq_inv A
  have hFrom : fromBlocks A11 B Bᴴ D = Aplain := by
    simpa [A11, B, D, Aplain, Matrix.conjTranspose_eq_transpose_of_trivial] using
      ldlHeadTailPlain_fromBlocks A hPos.1
  have h21 : Aplain.toBlocks₂₁ = Bᴴ := by
    ext i j
    have hEq := congrArg (fun M => M (Sum.inr i) (Sum.inl j)) hAplainPos.1.eq
    simpa [Aplain, B, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hEq.symm
  let x : Unit → R := -((A11⁻¹ * B) *ᵥ y)
  have hxy : Sum.elim x y ≠ 0 := by
    intro hzero
    apply hy
    funext i
    exact congrFun hzero (Sum.inr i)
  have hquad := hAplainPos.dotProduct_mulVec_pos hxy
  rw [← hFrom] at hquad
  rw [dotProduct_mulVec] at hquad
  have hschurEq :
      star (Sum.elim x y) ᵥ* (fromBlocks A11 B Bᴴ D) ⬝ᵥ (Sum.elim x y) =
        star (x + (A11⁻¹ * B) *ᵥ y) ᵥ* A11 ⬝ᵥ (x + (A11⁻¹ * B) *ᵥ y) +
          star y ᵥ* (D - Bᴴ * A11⁻¹ * B) ⬝ᵥ y := by
    simpa using
      (@Matrix.schur_complement_eq₁₁ _ _ _ inferInstance inferInstance inferInstance
        inferInstance inferInstance A11 B D x y pivotInv hA11Pos.1)
  rw [hschurEq] at hquad
  have hxzero : x + (A11⁻¹ * B) *ᵥ y = 0 := by
    ext u
    cases u
    simp [x]
  rw [hxzero, dotProduct_zero, zero_add, ← dotProduct_mulVec] at hquad
  have hslice : headSchurSlice ι A = D - Bᴴ * A11⁻¹ * B := by
    rw [show headSchurSlice ι A = D - Aplain.toBlocks₂₁ * A11⁻¹ * B by
      simp [headSchurSlice, headLowerFactor, headTailMatrix,
        Aplain, A11, B, D, hInv]]
    rw [h21]
  simpa [dotProduct_mulVec, hslice] using hquad


/-- The least-index Schur complement of a positive definite matrix is positive definite over
an `RCLike` field with trivial star. -/
lemma ldlSchurSlice_posDef
    {R : Type*} [RCLike R] [TrivialStar R]
    (A : Matrix ι ι R) (hPos : A.PosDef) :
    (headSchurSlice ι A).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (ldlSchurSlice_posSemidef A hPos).1
  intro y hy
  exact ldlSchurSlice_dotProduct_pos A hPos hy

omit [DecidableEq ι] in
/-- For a positive definite matrix, the lower elimination multiplier times the head block
recovers the lower off-diagonal block. -/
lemma ldlLowerFactor_mul_headBlock
    {R : Type*} [RCLike R] [TrivialStar R]
    (A : Matrix ι ι R) (hPos : A.PosDef) :
    let Aplain := headTailMatrix ι A
    let A11 : Matrix Unit Unit R := Aplain.toBlocks₁₁
    headLowerFactor ι A * A11 = Aplain.toBlocks₂₁ := by
  classical
  intro Aplain A11
  have hInv : headPivotInv ι A = A11⁻¹ := by
    simpa [A11, Aplain] using ldlHeadInv_eq_inv A
  have hA11EntryPos : 0 < A11 () () := by
    simpa [A11] using (ldlHeadBlock_posDef A hPos).diag_pos
  have hA11EntryNe : A11 () () ≠ 0 := ne_of_gt hA11EntryPos
  ext i j
  cases j
  simp [headLowerFactor, headTailMatrix, Aplain, A11, hInv, Matrix.mul_apply]
  rw [mul_assoc]
  have hcancel : (A11 () ())⁻¹ * A11 () () = 1 := inv_mul_cancel₀ hA11EntryNe
  have hcancel' :
      ((A.submatrix ⇑headTailEquiv.symm ⇑headTailEquiv.symm).toBlocks₁₁ () ())⁻¹ *
          (A.submatrix ⇑headTailEquiv.symm ⇑headTailEquiv.symm).toBlocks₁₁ () () = 1 := by
    exact hcancel
  rw [hcancel', mul_one]


end RecursiveHelpers

section RecursiveHelpers

variable [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]

omit [DecidableEq ι] in
private lemma ldlHeadBlock_mul_lowerFactorTranspose
    {R : Type*} [RCLike R] [TrivialStar R]
    (A : Matrix ι ι R) (hPos : A.PosDef) :
    let Aplain := headTailMatrix ι A
    let A11 : Matrix Unit Unit R := Aplain.toBlocks₁₁
    A11 * (headLowerFactor ι A)ᵀ = Aplain.toBlocks₁₂ := by
  classical
  intro Aplain A11
  have h21 : Aplain.toBlocks₂₁ = Aplain.toBlocks₁₂ᵀ := by
    have hAplainPos : Aplain.PosDef := hPos.submatrix (headTailEquiv (α := ι)).symm.injective
    ext i j
    have hEq := congrArg (fun M => M (Sum.inr i) (Sum.inl j)) hAplainPos.1.eq
    simpa [Aplain, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] using hEq.symm
  have hlower : headLowerFactor ι A * A11 = Aplain.toBlocks₂₁ :=
    ldlLowerFactor_mul_headBlock A hPos
  have htranspose := congrArg Matrix.transpose hlower
  have hA11 : A11ᵀ = A11 := by
    ext ⟨⟩ ⟨⟩
    rfl
  simpa only [Matrix.transpose_mul, h21, Matrix.transpose_transpose, hA11] using htranspose

omit [DecidableEq ι] in
/-- Adding the lower elimination multiplier times the upper off-diagonal block to the Schur
slice recovers the original tail block. -/
lemma ldlSchur_restore
    {R : Type*} [Ring R] [Inv R]
    (A : Matrix ι ι R) :
    let Aplain := headTailMatrix ι A
    headSchurSlice ι A + headLowerFactor ι A * Aplain.toBlocks₁₂ = Aplain.toBlocks₂₂ := by
  classical
  intro Aplain
  dsimp [headSchurSlice, headLowerFactor, headTailMatrix, Aplain]
  abel


/-- Given an LDL decomposition of the tail Schur complement, reconstruct an LDL decomposition
of the full matrix `A` via the block factorization `A = L * D * Lᵀ`. -/
theorem ldlHeadTailSchurLift
    {R : Type*} [RCLike R] [TrivialStar R]
    (A : Matrix ι ι R)
    (hPos : A.PosDef)
    (hP : HasLDLDecomposition (headSchurSlice ι A)) :
    HasLDLDecomposition A := by
  classical
  let Aplain : Matrix (Unit ⊕ TailIdx ι) (Unit ⊕ TailIdx ι) R :=
    headTailMatrix ι A
  let A11 : Matrix Unit Unit R := Aplain.toBlocks₁₁
  let A12 : Matrix Unit (TailIdx ι) R := Aplain.toBlocks₁₂
  let l : Matrix (TailIdx ι) Unit R := headLowerFactor ι A
  rcases hP with ⟨factors, hProps', hEq'⟩
  rcases factors with ⟨L', D'⟩
  rcases hProps' with ⟨hL', hDiag', hPosD'⟩
  have hEqSchur : headSchurSlice ι A = L' * D' * L'ᵀ := by
    simpa [HasLDLDecomposition, LDL_Schema] using hEq'
  let Lplain : Matrix (Unit ⊕ TailIdx ι) (Unit ⊕ TailIdx ι) R :=
    fromBlocks (1 : Matrix Unit Unit R) 0 l L'
  let Dplain : Matrix (Unit ⊕ TailIdx ι) (Unit ⊕ TailIdx ι) R :=
    fromBlocks A11 0 0 D'
  let s : Unit ⊕ TailIdx ι ≃ Unit ⊕ₗ TailIdx ι :=
    sumToLexEquiv Unit (TailIdx ι)
  let e : ι ≃ Unit ⊕ₗ TailIdx ι := headTailLexEquiv (α := ι)
  let Lblk : Matrix (Unit ⊕ₗ TailIdx ι) (Unit ⊕ₗ TailIdx ι) R :=
    fromBlocks (1 : Matrix Unit Unit R) 0 l L'
  have hA11Diag : A11.IsDiag := Matrix.isDiag_of_subsingleton A11
  have hDplainDiag : Dplain.IsDiag := by
    simpa [Dplain] using Matrix.IsDiag.fromBlocks hA11Diag hDiag'
  have hA11Positive : PositiveDiagonal A11 := by
    intro i
    cases i
    simpa [A11] using (ldlHeadBlock_posDef A hPos).diag_pos
  have hDplainPositive : PositiveDiagonal Dplain := by
    intro x
    rcases x with (_ | x)
    · simpa [Dplain, PositiveDiagonal] using hA11Positive ()
    · simpa [Dplain, PositiveDiagonal] using hPosD' x
  have hLblk : Components.Properties.IsUnitLowerTriangular Lblk := by
    rcases hL' with ⟨hLower, hdiag⟩
    constructor
    · dsimp [IsLowerTriangular, IsUpperTriangular, BlockTriangular, Lblk] at hLower ⊢
      intro i j hij
      rcases i with (⟨⟩ | i)
      · rcases j with (⟨⟩ | j)
        · exact (lt_irrefl () (Sum.Lex.inl_lt_inl_iff.mp hij)).elim
        · exfalso
          exact Sum.Lex.not_inr_lt_inl hij
      · rcases j with (⟨⟩ | j)
        · rfl
        · exact hLower (Sum.Lex.inr_lt_inr_iff.mp hij)
    · funext x
      rcases x with (⟨⟩ | x)
      · rfl
      · change L' x x = (1 : R)
        exact congrFun hdiag x
  have hlower : l * A11 = Aplain.toBlocks₂₁ :=
    ldlLowerFactor_mul_headBlock A hPos
  have hupper : A11 * lᵀ = A12 :=
    ldlHeadBlock_mul_lowerFactorTranspose A hPos
  have hrestore : headSchurSlice ι A + l * A12 = Aplain.toBlocks₂₂ :=
    ldlSchur_restore A
  have hEqPlain : Aplain = Lplain * Dplain * Lplainᵀ := by
    calc
      Aplain = fromBlocks A11 A12 Aplain.toBlocks₂₁ Aplain.toBlocks₂₂ := by
        simpa [Aplain] using (fromBlocks_toBlocks Aplain).symm
      _ = fromBlocks A11 (A11 * lᵀ) (l * A11)
            (l * (A11 * lᵀ) + L' * D' * L'ᵀ) := by
        rw [hupper, hlower]
        congr 1
        have hrestore' : Aplain.toBlocks₂₂ = l * A12 + L' * D' * L'ᵀ := by
          calc
            Aplain.toBlocks₂₂ = headSchurSlice ι A + l * A12 := by
              simpa [add_comm] using hrestore.symm
            _ = l * A12 + L' * D' * L'ᵀ := by
              rw [hEqSchur]
              abel
        exact hrestore'
      _ = Lplain * Dplain * Lplainᵀ := by
        simp [Lplain, Dplain, Matrix.fromBlocks_transpose, fromBlocks_multiply, Matrix.mul_assoc]
  let L : Matrix ι ι R :=
    Matrix.reindex (headTailEquiv (α := ι)).symm (headTailEquiv (α := ι)).symm Lplain
  let D : Matrix ι ι R :=
    Matrix.reindex (headTailEquiv (α := ι)).symm (headTailEquiv (α := ι)).symm Dplain
  refine ⟨(L, D), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · have hLlex :
          Components.Properties.IsUnitLowerTriangular (Matrix.reindex e.symm e.symm Lblk) := by
        exact
          (Components.Properties.isUnitLowerTriangular_reindex
            (e := e)
            (h_mono := headTailLexEquiv_strictMono (α := ι))
            (A := Matrix.reindex e.symm e.symm Lblk)).2
            (by simpa using hLblk)
      have hL_eq : Matrix.reindex e.symm e.symm Lblk = L := by
        have hLblk_eq : Matrix.reindex s s Lplain = Lblk := by
          simpa [Lplain, Lblk, s] using
            (reindex_sumToLex_fromBlocks
              (A₁₁ := (1 : Matrix Unit Unit R)) (A₁₂ := 0) (A₂₁ := l) (A₂₂ := L'))
        calc
          Matrix.reindex e.symm e.symm Lblk =
              Matrix.reindex e.symm e.symm (Matrix.reindex s s Lplain) := by
            rw [hLblk_eq]
          _ = L := by
            ext i j
            simp [L, Lplain, e, s, headTailLexEquiv, Matrix.reindex_apply]
      simpa [hL_eq] using hLlex
    · exact hDplainDiag.submatrix (headTailEquiv (α := ι)).injective
    · exact positiveDiagonal_reindex_equiv (e := (headTailEquiv (α := ι)).symm) hDplainPositive
  · have hEqPlain' : Aplain = Lplain * (Dplain * Lplainᵀ) := by
        simpa [Matrix.mul_assoc] using hEqPlain
    have hEqRe := congrArg
        (Matrix.reindex (headTailEquiv (α := ι)).symm (headTailEquiv (α := ι)).symm)
        hEqPlain'
    have hRhsReindex :
        Matrix.reindex (headTailEquiv (α := ι)).symm (headTailEquiv (α := ι)).symm
            (Lplain * (Dplain * Lplainᵀ)) = L * (D * Lᵀ) := by
      simp [L, D, Matrix.submatrix_mul_equiv]
    rw [hRhsReindex] at hEqRe
    simpa [Aplain, headTailMatrix, LDL_Schema, Matrix.mul_assoc] using hEqRe


end RecursiveHelpers

/-- The `SquareStrategyCore` for LDL: no transformation step (trivial), reduce via Schur
complement, recurse on the smaller tail index type. -/
noncomputable def ldl_strategy_core {R : Type*} [RCLike R] [TrivialStar R] :
    SquareStrategyCore R where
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
        reduction := headSchurReduction (R := R) ι
        goal_is_sliceable := by rfl
        μ := fun _ => Fintype.card ι
        μ_slice := fun _ => Fintype.card (TailIdx ι)
        μ_mono := ?_
        slice_progress := ?_ }
    · intro A t
      cases t
      simp
    · intro A hA
      have hlt : Fintype.card (TailIdx ι) < Fintype.card ι := by
        simpa [TailIdx] using
          (Fintype.card_subtype_lt
            (p := fun a : ι => a ≠ headElem (α := ι))
            (x := headElem (α := ι)) (by simp))
      simpa using hlt
  μ_eq := by
    intro ι fι dι oι nι A
    rfl
  μ_slice_eq := by
    intro ι fι dι oι nι B
    rfl

/-- Coercion of `LDL_P` to a sub-universe predicate so it can be used as the transport target
in `SquareStrategyProofData`. -/
def LDL_P_sub {R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    (x_sub : PosSquareUniverse R) : Prop :=
  LDL_P (x_sub : SquareUniverse R)

/-- On the positive-dimensional square universe, the restricted LDL predicate agrees with
the predicate on the underlying square matrix. -/
@[simp] theorem ldl_P_compat
    {R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    (x_sub : PosSquareUniverse R) :
    LDL_P_sub x_sub ↔ LDL_P (x_sub : SquareUniverse R) :=
  Iff.rfl

/-- If a square matrix lies outside the positive-dimensional universe or its dimension is at
most zero, its index type is empty and the empty-index LDL factorization gives `LDL_P`. -/
theorem ldl_base_univ
    {R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    (x : SquareUniverse R) :
    ((∀ (x_sub : PosSquareUniverse R), (x_sub : SquareUniverse R) ≠ x) ∨
      squareSubtypeμ x ≤ squareSubtypeμBase) →
      LDL_P x := by
  intro hx _
  have hzero : Fintype.card x.ι = 0 := squareSubtypeBaseDimEqZero x hx
  exact @base_ldl_empty x.ι R inferInstance inferInstance inferInstance
    inferInstance inferInstance (Fintype.card_eq_zero_iff.mp hzero) x.A

/-- The `SquareStrategyProofData` for LDL: transport (trivial, no real transformation) and
lift (apply `ldlHeadTailSchurLift` once the tail IH is available). -/
noncomputable def ldl_strategy_proof {R : Type*} [RCLike R] [TrivialStar R] :
    SquareStrategyProofData R LDL_P ldl_strategy_core where
  transport := by
    intro ι fι dι oι nι A B hBA hP
    rcases hBA with rfl | ⟨t, rfl⟩
    · exact hP
    · simpa [ldl_strategy_core, trivialSquareTransform] using hP
  lift := by
    intro ι fι dι oι nι A hA hP hPos
    have hSlicePos : (headSchurSlice ι A).PosDef :=
      ldlSchurSlice_posDef A hPos
    exact ldlHeadTailSchurLift A hPos
      (by
        refine hP ?_
        simpa [ldl_strategy_core, headSchurReduction, headSchurReductionWith] using hSlicePos)

/-- Bundles the LDL strategy core and proof data into a `SquareStrategyData` record, ready for
use by the descent driver. -/
noncomputable def ldl_strategy_data {R : Type*} [RCLike R] [TrivialStar R] :
    SquareStrategyData R LDL_P :=
  mkSquareStrategyData ldl_strategy_core ldl_strategy_proof

end Presentation

end MatDecompFormal.Instances

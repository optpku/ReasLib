/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.UnitLowerTriangular
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.DecompositionDriver
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.HeadTail
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Lifting.LowLevel
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Properties.Reindex
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.PLU.Strategy
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.PLU.Details

/-!
# PLU Direct Support

The head-tail PLU strategy lifts a factorization of the tail submatrix when
the head column vanishes, or of the Schur complement when the head pivot is nonzero.
-/

namespace MatDecompFormal.Instances

open Matrix hiding IsLowerTriangular IsUpperTriangular
open MatDecompFormal.Framework
open MatDecompFormal.Components
open MatDecompFormal.Components.Properties

variable {ι : Type} {R : Type*} [Fintype ι] [LinearOrder ι]

section ZeroColumnHelpers

variable [Semiring R] [Nonempty ι]

private lemma zeroColumn_headTail_blocks
    (A : Matrix ι ι R)
    (hZero : PLUZeroColumnReady ι A) :
    let Ablk := Matrix.reindex (headTailLexEquiv (α := ι)) (headTailLexEquiv (α := ι)) A
    Ablk.toBlocks₁₁ = 0 ∧ Ablk.toBlocks₂₁ = 0 := by
  classical
  dsimp
  constructor
  · ext i j
    cases i
    cases j
    have hhead := hZero (headElem (α := ι))
    exact hhead
  · ext i j
    cases j
    have hcol := hZero i
    exact hcol

private lemma isPermutation_blockDiag_one
    {β : Type*} [Fintype β] [DecidableEq β]
    {P' : Matrix β β R} (hP' : IsPermutation P') :
    IsPermutation
      (fromBlocks (1 : Matrix Unit Unit R) 0 0 P' : Matrix (Unit ⊕ₗ β) (Unit ⊕ₗ β) R) := by
  classical
  rcases hP' with ⟨σ, rfl⟩
  let Aplain : Matrix (Unit ⊕ β) (Unit ⊕ β) R :=
    fromBlocks (1 : Matrix Unit Unit R) 0 0 ((Equiv.toPEquiv σ).toMatrix)
  have hplain : IsPermutation Aplain := by
    refine ⟨Equiv.Perm.sumCongr (Equiv.refl Unit) σ, ?_⟩
    ext i j
    cases i <;> cases j <;> simp [Aplain]
  have hreindex :
      (Aplain.reindex (sumToLexEquiv Unit β) (sumToLexEquiv Unit β)) =
        (fromBlocks (1 : Matrix Unit Unit R) 0 0 ((Equiv.toPEquiv σ).toMatrix) :
          Matrix (Unit ⊕ₗ β) (Unit ⊕ₗ β) R) := by
    ext i j
    cases i <;> cases j <;> rfl
  have hlex :
      IsPermutation (Aplain.reindex (sumToLexEquiv Unit β) (sumToLexEquiv Unit β)) :=
    (isPermutation_reindex (e := sumToLexEquiv Unit β) (A := Aplain)).1 hplain
  rw [hreindex] at hlex
  exact hlex

end ZeroColumnHelpers

section PivotReadyHelpers

variable [DecidableEq ι] [Nonempty ι]

omit [DecidableEq ι] in
private lemma pivotLowerFactor_mul_headBlock
    [DivisionRing R]
    (A : Matrix ι ι R)
    (hPivot : PLUPivotReady ι A) :
    let A' := pluHeadTailPlain ι A
    pluPivotLowerFactor ι A * A'.toBlocks₁₁ = A'.toBlocks₂₁ := by
  classical
  ext i j
  cases j
  have h_inv :
      (A (headElem (α := ι)) (headElem (α := ι)))⁻¹ * A (headElem (α := ι)) (headElem (α := ι)) = 1 :=
    inv_mul_cancel₀ hPivot
  simp [pluPivotLowerFactor, pluHeadTailPlain, pluHeadInv, Matrix.mul_apply,
    Matrix.toBlocks₂₁, Matrix.toBlocks₁₁, Matrix.reindex_apply, h_inv, mul_assoc]

private lemma pivotReady_plain_equation
    [DivisionRing R]
    (A : Matrix ι ι R)
    (hPivot : PLUPivotReady ι A)
    {P' L' U' : Matrix (PLUTailIdx ι) (PLUTailIdx ι) R}
    (hEq' : P' * pluSchurSlice ι A = L' * U') :
    let Aplain := pluHeadTailPlain ι A
    let l := pluPivotLowerFactor ι A
    let L21 : Matrix (PLUTailIdx ι) Unit R := P' * l
    let Pplain : Matrix (Unit ⊕ PLUTailIdx ι) (Unit ⊕ PLUTailIdx ι) R :=
      fromBlocks (1 : Matrix Unit Unit R) 0 0 P'
    let Lplain : Matrix (Unit ⊕ PLUTailIdx ι) (Unit ⊕ PLUTailIdx ι) R :=
      fromBlocks (1 : Matrix Unit Unit R) 0 L21 L'
    let Uplain : Matrix (Unit ⊕ PLUTailIdx ι) (Unit ⊕ PLUTailIdx ι) R :=
      fromBlocks Aplain.toBlocks₁₁ Aplain.toBlocks₁₂ 0 U'
    Pplain * Aplain = Lplain * Uplain := by
  classical
  dsimp
  let Aplain : Matrix (Unit ⊕ PLUTailIdx ι) (Unit ⊕ PLUTailIdx ι) R := pluHeadTailPlain ι A
  let l : Matrix (PLUTailIdx ι) Unit R := pluPivotLowerFactor ι A
  let L21 : Matrix (PLUTailIdx ι) Unit R := P' * l
  have hlA11 : l * Aplain.toBlocks₁₁ = Aplain.toBlocks₂₁ := by
    simpa [l, Aplain] using pivotLowerFactor_mul_headBlock A hPivot
  have hA21_factor : L21 * Aplain.toBlocks₁₁ = P' * Aplain.toBlocks₂₁ := by
    calc
      (P' * l) * Aplain.toBlocks₁₁ = P' * (l * Aplain.toBlocks₁₁) := by
        rw [Matrix.mul_assoc]
      _ = P' * Aplain.toBlocks₂₁ := by
        rw [hlA11]
  have hSchur_restore : pluSchurSlice ι A + l * Aplain.toBlocks₁₂ = Aplain.toBlocks₂₂ := by
    dsimp [pluSchurSlice, pluPivotLowerFactor, pluHeadTailPlain, l, Aplain]
    abel
  have hA22_factor : L21 * Aplain.toBlocks₁₂ + L' * U' = P' * Aplain.toBlocks₂₂ := by
    calc
      (P' * l) * Aplain.toBlocks₁₂ + L' * U' = (P' * l) * Aplain.toBlocks₁₂ + P' * pluSchurSlice ι A := by
        rw [hEq']
      _ = P' * (l * Aplain.toBlocks₁₂) + P' * pluSchurSlice ι A := by
        rw [Matrix.mul_assoc]
      _ = P' * (l * Aplain.toBlocks₁₂ + pluSchurSlice ι A) := by
        rw [← Matrix.mul_add]
      _ = P' * Aplain.toBlocks₂₂ := by
        rw [add_comm, hSchur_restore]
  let Pplain : Matrix (Unit ⊕ PLUTailIdx ι) (Unit ⊕ PLUTailIdx ι) R :=
    fromBlocks (1 : Matrix Unit Unit R) 0 0 P'
  let Lplain : Matrix (Unit ⊕ PLUTailIdx ι) (Unit ⊕ PLUTailIdx ι) R :=
    fromBlocks (1 : Matrix Unit Unit R) 0 L21 L'
  let Uplain : Matrix (Unit ⊕ PLUTailIdx ι) (Unit ⊕ PLUTailIdx ι) R :=
    fromBlocks Aplain.toBlocks₁₁ Aplain.toBlocks₁₂ 0 U'
  calc
    Pplain * Aplain
        = Pplain *
            (fromBlocks Aplain.toBlocks₁₁ Aplain.toBlocks₁₂ Aplain.toBlocks₂₁ Aplain.toBlocks₂₂ :
              Matrix (Unit ⊕ PLUTailIdx ι) (Unit ⊕ PLUTailIdx ι) R) := by
              simpa using congrArg (fun M => Pplain * M) (fromBlocks_toBlocks Aplain).symm
    _ = fromBlocks Aplain.toBlocks₁₁ Aplain.toBlocks₁₂
          (P' * Aplain.toBlocks₂₁) (P' * Aplain.toBlocks₂₂) := by
          simpa [Pplain] using
            (block_P_mul_A
              (A₁₁ := Aplain.toBlocks₁₁)
              (A₁₂ := Aplain.toBlocks₁₂)
              (A₂₁ := Aplain.toBlocks₂₁)
              (A₂₂ := Aplain.toBlocks₂₂)
              (P' := P'))
    _ = fromBlocks Aplain.toBlocks₁₁ Aplain.toBlocks₁₂
          (L21 * Aplain.toBlocks₁₁) (L21 * Aplain.toBlocks₁₂ + L' * U') := by
          rw [← hA21_factor, ← hA22_factor]
    _ = Lplain * Uplain := by
          symm
          simpa [Lplain, Uplain, L21] using
            (block_L_mul_U
              (L₂₁ := L21)
              (L' := L')
              (U₁₁ := Aplain.toBlocks₁₁)
              (U₁₂ := Aplain.toBlocks₁₂)
              (U' := U'))


end PivotReadyHelpers

section ZeroColumnLift

variable [DecidableEq ι] [Semiring R] [Nonempty ι]

/-- If the head column of a square matrix over a semiring vanishes, a PLU
factorization of the tail submatrix extends to a PLU factorization of the whole matrix. -/
theorem zeroColumn_pluHeadTailSubmatrixLift
    (A : Matrix ι ι R)
    (hZero : PLUZeroColumnReady ι A)
    (hP :
      HasPLU
        (A.submatrix
          (fun i : PLUTailIdx ι => headTailEquiv.symm (Sum.inr i))
          (fun j : PLUTailIdx ι => headTailEquiv.symm (Sum.inr j)))) :
    HasPLU A := by
  classical
  let e0 : ι ≃ Unit ⊕ PLUTailIdx ι := headTailEquiv (α := ι)
  let s : Unit ⊕ PLUTailIdx ι ≃ Unit ⊕ₗ PLUTailIdx ι := sumToLexEquiv Unit (PLUTailIdx ι)
  let e : ι ≃ Unit ⊕ₗ PLUTailIdx ι := headTailLexEquiv (α := ι)
  let Aplain : Matrix (Unit ⊕ PLUTailIdx ι) (Unit ⊕ PLUTailIdx ι) R := Matrix.reindex e0 e0 A
  have hSlice :
      A.submatrix
          (fun i : PLUTailIdx ι => headTailEquiv.symm (Sum.inr i))
          (fun j : PLUTailIdx ι => headTailEquiv.symm (Sum.inr j)) =
        Aplain.toBlocks₂₂ := by
    simpa [Aplain, e0] using
      (submatrix_inr_inr_eq_toBlocks₂₂ e0 e0 A)
  have hPplain : HasPLU Aplain.toBlocks₂₂ := by
    rwa [hSlice] at hP
  have hAblk : Matrix.reindex s s Aplain = Matrix.reindex e e A := by
    ext i j
    simp [Aplain, e0, e, s, headTailLexEquiv, Matrix.reindex_apply]
  have hBlocks := zeroColumn_headTail_blocks A hZero
  change (Matrix.reindex e e A).toBlocks₁₁ = 0 ∧ (Matrix.reindex e e A).toBlocks₂₁ = 0
    at hBlocks
  rw [← hAblk] at hBlocks
  obtain ⟨hA11, hA21⟩ : Aplain.toBlocks₁₁ = 0 ∧ Aplain.toBlocks₂₁ = 0 := hBlocks
  rcases hPplain with ⟨⟨P', L', U'⟩, ⟨hPerm', hL', hU'⟩, hEq'⟩
  let Pplain : Matrix (Unit ⊕ PLUTailIdx ι) (Unit ⊕ PLUTailIdx ι) R :=
    fromBlocks (1 : Matrix Unit Unit R) 0 0 P'
  let Lplain : Matrix (Unit ⊕ PLUTailIdx ι) (Unit ⊕ PLUTailIdx ι) R :=
    fromBlocks (1 : Matrix Unit Unit R) 0 0 L'
  let Uplain : Matrix (Unit ⊕ PLUTailIdx ι) (Unit ⊕ PLUTailIdx ι) R :=
    fromBlocks (0 : Matrix Unit Unit R) Aplain.toBlocks₁₂ 0 U'
  have hPlainEq : Pplain * Aplain = Lplain * Uplain := by
    calc
      Pplain * Aplain
          = Pplain *
              (fromBlocks Aplain.toBlocks₁₁ Aplain.toBlocks₁₂ Aplain.toBlocks₂₁ Aplain.toBlocks₂₂ :
                Matrix (Unit ⊕ PLUTailIdx ι) (Unit ⊕ PLUTailIdx ι) R) := by
                simpa using congrArg (fun M => Pplain * M) (fromBlocks_toBlocks Aplain).symm
      _ = fromBlocks Aplain.toBlocks₁₁ Aplain.toBlocks₁₂
            (P' * Aplain.toBlocks₂₁) (P' * Aplain.toBlocks₂₂) := by
            simpa [Pplain] using
              (block_P_mul_A
                (A₁₁ := Aplain.toBlocks₁₁)
                (A₁₂ := Aplain.toBlocks₁₂)
                (A₂₁ := Aplain.toBlocks₂₁)
                (A₂₂ := Aplain.toBlocks₂₂)
                (P' := P'))
      _ = fromBlocks (0 : Matrix Unit Unit R) Aplain.toBlocks₁₂ 0 (P' * Aplain.toBlocks₂₂) := by
            rw [hA11, hA21]
            simp
      _ = fromBlocks (0 : Matrix Unit Unit R) Aplain.toBlocks₁₂ 0 (L' * U') := by
            rw [hEq']
      _ = Lplain * Uplain := by
            symm
            simpa [Lplain, Uplain] using
              (block_diag_L_mul_block_U
                (L' := L')
                (U₁₂ := Aplain.toBlocks₁₂)
                (U' := U'))
  let Pblk : Matrix (Unit ⊕ₗ PLUTailIdx ι) (Unit ⊕ₗ PLUTailIdx ι) R :=
    fromBlocks (1 : Matrix Unit Unit R) 0 0 P'
  let Lblk : Matrix (Unit ⊕ₗ PLUTailIdx ι) (Unit ⊕ₗ PLUTailIdx ι) R :=
    fromBlocks (1 : Matrix Unit Unit R) 0 0 L'
  let Ublk : Matrix (Unit ⊕ₗ PLUTailIdx ι) (Unit ⊕ₗ PLUTailIdx ι) R :=
    fromBlocks (0 : Matrix Unit Unit R) (Matrix.reindex s s Aplain).toBlocks₁₂ 0 U'
  have hUblk_def :
      Ublk = fromBlocks (0 : Matrix Unit Unit R) (Matrix.reindex e e A).toBlocks₁₂ 0 U' := by
    ext i j
    rcases i with (_ | i) <;> rcases j with (_ | j) <;>
      simp [Ublk, hAblk]
  have hBlkEq : Pblk * Matrix.reindex e e A = Lblk * Ublk := by
    rw [← hAblk]
    change (Matrix.reindex s s Pplain) * (Matrix.reindex s s Aplain) =
      (Matrix.reindex s s Lplain) * (Matrix.reindex s s Uplain)
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, hPlainEq]
  have hTransport :=
    schur_case_transport_back
      (A := A)
      (e := e)
      (P_blk := Pblk)
      (L_blk := Lblk)
      (U_blk := Ublk)
      hBlkEq
  have hPermBlk : IsPermutation Pblk :=
    isPermutation_blockDiag_one hPerm'
  have hLblk : Components.Properties.IsUnitLowerTriangular Lblk := by
    apply (Matrix.isUnitLowerTriangular_iff_transpose Lblk).1
    exact Matrix.IsUnitLowerTriangular.fromBlocks_sumLex 0
      (Matrix.isUnitLowerTriangular_one (ι := Unit))
      ((Matrix.isUnitLowerTriangular_iff_transpose L').2 hL')
  have hUblk : IsUpperTriangular Ublk := by
    rw [hUblk_def]
    exact Matrix.blockTriangular_fromBlocks_sumLex _
      (Matrix.BlockTriangular.of_subsingleton (0 : Matrix Unit Unit R) id) hU'
  have hPerm : IsPermutation (Matrix.reindex e.symm e.symm Pblk) := by
    exact
      (isPermutation_reindex (e := e) (A := Matrix.reindex e.symm e.symm Pblk)).2
        (by simpa using hPermBlk)
  have hL :
      Components.Properties.IsUnitLowerTriangular (Matrix.reindex e.symm e.symm Lblk) := by
    exact
      (Components.Properties.isUnitLowerTriangular_reindex
        (e := e)
        (h_mono := headTailLexEquiv_strictMono (α := ι))
        (A := Matrix.reindex e.symm e.symm Lblk)).2
        (by simpa using hLblk)
  have hU : IsUpperTriangular (Matrix.reindex e.symm e.symm Ublk) := by
    exact
      (isUpperTriangular_reindex
        (e := e)
        (h_mono := headTailLexEquiv_strictMono (α := ι))
        (A := Matrix.reindex e.symm e.symm Ublk)).2
        (by simpa using hUblk)
  refine ⟨(Matrix.reindex e.symm e.symm Pblk,
      Matrix.reindex e.symm e.symm Lblk,
      Matrix.reindex e.symm e.symm Ublk), ?_, ?_⟩
  · exact ⟨hPerm, hL, hU⟩
  · exact hTransport

end ZeroColumnLift

section PivotLift

/-- For a square matrix over a division ring with a nontrivial index type and a
nonzero head pivot, a PLU factorization of the head-pivot Schur complement extends to
a PLU factorization of the whole matrix. -/
theorem nontrivial_pivotReady_pluHeadTailSchurLift
    {ι : Type} [DivisionRing R] (fι : Fintype ι) (dι : DecidableEq ι) (oι : LinearOrder ι) (nι : Nonempty ι)
    [Nontrivial ι]
    (A : Matrix ι ι R)
    (hPivot : PLUPivotReady ι A)
    (hP : HasPLU (pluSchurSlice ι A)) :
    HasPLU A := by
  classical
  rcases hP with ⟨⟨P', L', U'⟩, ⟨hPerm', hL', hU'⟩, hEq'⟩
  let e0 : ι ≃ Unit ⊕ PLUTailIdx ι := headTailEquiv (α := ι)
  let s : Unit ⊕ PLUTailIdx ι ≃ Unit ⊕ₗ PLUTailIdx ι := sumToLexEquiv Unit (PLUTailIdx ι)
  let e : ι ≃ Unit ⊕ₗ PLUTailIdx ι := headTailLexEquiv (α := ι)
  let Aplain : Matrix (Unit ⊕ PLUTailIdx ι) (Unit ⊕ PLUTailIdx ι) R := pluHeadTailPlain ι A
  let Ablk : Matrix (Unit ⊕ₗ PLUTailIdx ι) (Unit ⊕ₗ PLUTailIdx ι) R := Matrix.reindex e e A
  let l : Matrix (PLUTailIdx ι) Unit R := pluPivotLowerFactor ι A
  let L21 : Matrix (PLUTailIdx ι) Unit R := P' * l
  let Pplain : Matrix (Unit ⊕ PLUTailIdx ι) (Unit ⊕ PLUTailIdx ι) R := fromBlocks (1 : Matrix Unit Unit R) 0 0 P'
  let Lplain : Matrix (Unit ⊕ PLUTailIdx ι) (Unit ⊕ PLUTailIdx ι) R := fromBlocks (1 : Matrix Unit Unit R) 0 L21 L'
  let Uplain : Matrix (Unit ⊕ PLUTailIdx ι) (Unit ⊕ PLUTailIdx ι) R := fromBlocks Aplain.toBlocks₁₁ Aplain.toBlocks₁₂ 0 U'
  let Pblk : Matrix (Unit ⊕ₗ PLUTailIdx ι) (Unit ⊕ₗ PLUTailIdx ι) R := fromBlocks (1 : Matrix Unit Unit R) 0 0 P'
  let Lblk : Matrix (Unit ⊕ₗ PLUTailIdx ι) (Unit ⊕ₗ PLUTailIdx ι) R := fromBlocks (1 : Matrix Unit Unit R) 0 L21 L'
  let Ublk : Matrix (Unit ⊕ₗ PLUTailIdx ι) (Unit ⊕ₗ PLUTailIdx ι) R := fromBlocks Ablk.toBlocks₁₁ Ablk.toBlocks₁₂ 0 U'
  have hPlainEq := pivotReady_plain_equation A hPivot hEq'
  have hAblk : Matrix.reindex s s Aplain = Ablk := by
    exact reindex_reindex e0 e0 s s A
  have hA11blk : Aplain.toBlocks₁₁ = Ablk.toBlocks₁₁ := by
    exact congrArg Matrix.toBlocks₁₁ hAblk
  have hA12blk : Aplain.toBlocks₁₂ = Ablk.toBlocks₁₂ := by
    exact congrArg Matrix.toBlocks₁₂ hAblk
  have hPblk_def : Matrix.reindex s s Pplain = Pblk := by
    simpa [Pplain, Pblk] using
      (reindex_sumToLex_fromBlocks
        (A₁₁ := (1 : Matrix Unit Unit R)) (A₁₂ := 0) (A₂₁ := 0) (A₂₂ := P'))
  have hLblk_def : Matrix.reindex s s Lplain = Lblk := by
    simpa [Lplain, Lblk] using
      (reindex_sumToLex_fromBlocks
        (A₁₁ := (1 : Matrix Unit Unit R)) (A₁₂ := 0) (A₂₁ := L21) (A₂₂ := L'))
  have hUblk_def : Matrix.reindex s s Uplain = Ublk := by
    simpa [Uplain, Ublk, hA11blk, hA12blk] using
      (reindex_sumToLex_fromBlocks
        (A₁₁ := Aplain.toBlocks₁₁) (A₁₂ := Aplain.toBlocks₁₂) (A₂₁ := 0) (A₂₂ := U'))
  have hReindexed := congrArg (Matrix.reindex s s) hPlainEq
  have hBlkEq : Pblk * Ablk = Lblk * Ublk := by
    rw [← hPblk_def, ← hAblk, ← hLblk_def, ← hUblk_def]
    simpa using hReindexed
  have hTransport :=
    schur_case_transport_back
      (A := A)
      (e := e)
      (P_blk := Pblk)
      (L_blk := Lblk)
      (U_blk := Ublk)
      hBlkEq
  have hPermBlk : IsPermutation Pblk := by
    exact isPermutation_blockDiag_one (β := PLUTailIdx ι) hPerm'
  have hLblk : Components.Properties.IsUnitLowerTriangular Lblk := by
    apply (Matrix.isUnitLowerTriangular_iff_transpose Lblk).1
    exact Matrix.IsUnitLowerTriangular.fromBlocks_sumLex L21
      (Matrix.isUnitLowerTriangular_one (ι := Unit))
      ((Matrix.isUnitLowerTriangular_iff_transpose L').2 hL')
  have hUblk : IsUpperTriangular Ublk := by
    exact Matrix.blockTriangular_fromBlocks_sumLex _
      (Matrix.BlockTriangular.of_subsingleton Ablk.toBlocks₁₁ id) hU'
  have hPerm : IsPermutation (Matrix.reindex e.symm e.symm Pblk) := by
    exact
      (isPermutation_reindex (e := e) (A := Matrix.reindex e.symm e.symm Pblk)).2
        (by simpa using hPermBlk)
  have hL :
      Components.Properties.IsUnitLowerTriangular (Matrix.reindex e.symm e.symm Lblk) := by
    exact
      (Components.Properties.isUnitLowerTriangular_reindex
        (e := e)
        (h_mono := headTailLexEquiv_strictMono (α := ι))
        (A := Matrix.reindex e.symm e.symm Lblk)).2
        (by simpa using hLblk)
  have hU : IsUpperTriangular (Matrix.reindex e.symm e.symm Ublk) := by
    exact
      (isUpperTriangular_reindex
        (e := e)
        (h_mono := headTailLexEquiv_strictMono (α := ι))
        (A := Matrix.reindex e.symm e.symm Ublk)).2
        (by simpa using hUblk)
  refine ⟨(Matrix.reindex e.symm e.symm Pblk,
      Matrix.reindex e.symm e.symm Lblk,
      Matrix.reindex e.symm e.symm Ublk), ?_, ?_⟩
  · exact ⟨hPerm, hL, hU⟩
  · exact hTransport

end PivotLift

/-- The head-tail strategy lifts a PLU factorization of its selected slice to a PLU
factorization of the whole matrix. For a subsingleton index type, both the permutation
and lower factors can be taken to be the identity. -/
theorem pluHeadTailSubmatrixLift [DivisionRing R] :
    SquareStrategyLiftType
      (fun x : SquareUniverse R => HasPLU x.A)
      pluHeadTailSubmatrixStrategyCore := by
  intro ι fι dι oι nι A hA hP
  by_cases h_sub : Subsingleton ι
  · exact @base_plu_subsingleton ι R fι dι oι _ h_sub A
  · by_cases hPivot : PLUPivotReady ι A
    · have hslice :
          ((pluHeadTailSubmatrixStrategyCore.strategy fι dι oι nι).reduction.slice A hA) =
            pluSchurSlice ι A := by
        dsimp [pluHeadTailSubmatrixStrategyCore, pluHeadTailReduction,
          pluPivotSchurReduction, pluZeroColumnReduction,
          MatDecompFormal.Abstractions.ReductionMethod.try_else]
        exact dite_eq_left hPivot
      exact @nontrivial_pivotReady_pluHeadTailSchurLift _ _ _ fι dι oι nι
        (not_subsingleton_iff_nontrivial.mp h_sub) A hPivot (hslice ▸ hP)
    · have hZero : PLUZeroColumnReady ι A := hA.resolve_left hPivot
      have hslice :
          ((pluHeadTailSubmatrixStrategyCore.strategy fι dι oι nι).reduction.slice A hA) =
            A.submatrix
              (fun i : PLUTailIdx ι => headTailEquiv.symm (Sum.inr i))
              (fun j : PLUTailIdx ι => headTailEquiv.symm (Sum.inr j)) := by
        dsimp [pluHeadTailSubmatrixStrategyCore, pluHeadTailReduction,
          pluPivotSchurReduction, pluZeroColumnReduction,
          MatDecompFormal.Abstractions.ReductionMethod.try_else]
        exact dite_eq_right hPivot
      exact zeroColumn_pluHeadTailSubmatrixLift A hZero (hslice ▸ hP)

end MatDecompFormal.Instances

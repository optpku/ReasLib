/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.HeadTail
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.Reindex
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.BlockAlgebra
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Lifting.LowLevel
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Properties.Reindex
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Properties.Triangular
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.QR.Details
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.QR.Strategy

/-!
# Lifting QR Factorizations

These lemmas lift a QR factorization from the tail submatrix of a QR-ready
matrix by extending the factors in the head-tail block decomposition.
-/

namespace MatDecompFormal.Instances

open Matrix hiding IsLowerTriangular IsUpperTriangular
open MatDecompFormal.Framework
open MatDecompFormal.Components
open MatDecompFormal.Components.Properties

variable {ι : Type*}
variable {R : Type*}

section SliceHelpers

/-- Deleting the least row and column gives the lower-right block in the
lexicographic head-tail reindexing. -/
lemma qr_headTailSlice_eq_tailBlock
    {ι : Type*} {R : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι R) :
    A.submatrix
        (fun i : QRTailIdx ι => headTailEquiv.symm (Sum.inr i))
        (fun j : QRTailIdx ι => headTailEquiv.symm (Sum.inr j)) =
      (Matrix.reindex (headTailLexEquiv (α := ι)) (headTailLexEquiv (α := ι)) A).toBlocks₂₂ := by
  exact submatrix_inr_inr_eq_toBlocks₂₂ headTailEquiv headTailEquiv A

end SliceHelpers

section BlockHelpers

variable [Semiring R]

/-- On the plain sum of a singleton and an ordered type, a block matrix with
zero lower-left block and an upper triangular tail block is upper triangular.
The plain sum has no comparisons between the two summands. -/
lemma isUpperTriangular_qrUpper
    {β : Type*} [LinearOrder β]
    (A₁₁ : Matrix Unit Unit R) (A₁₂ : Matrix Unit β R)
    {R' : Matrix β β R} (hR' : IsUpperTriangular R') :
    IsUpperTriangular
      (fromBlocks A₁₁ A₁₂ 0 R' : Matrix (Unit ⊕ β) (Unit ⊕ β) R) := by
  dsimp [IsUpperTriangular, BlockTriangular] at hR' ⊢
  intro i j hij
  rcases i with (_ | i)
  · rcases j with (_ | j)
    · simpa using hij
    · exfalso
      exact Sum.not_inr_lt_inl hij
  · rcases j with (_ | j)
    · simp
    · exact hR' (Sum.inr_lt_inr_iff.mp hij)

end BlockHelpers

section RecursiveLift

variable [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
variable [Semiring R]

/-- Lift a QR decomposition of the tail slice back across a QR-ready head-tail split. -/
theorem qrReady_headTailSubmatrixLift
    (A : Matrix ι ι R)
    (hA : QRReady ι A)
    (hP :
      HasQR
        (A.submatrix
          (fun i : QRTailIdx ι => headTailEquiv.symm (Sum.inr i))
          (fun j : QRTailIdx ι => headTailEquiv.symm (Sum.inr j)))) :
    HasQR A := by
  classical
  let e : ι ≃ Unit ⊕ₗ QRTailIdx ι := headTailLexEquiv (α := ι)
  let Ablk : Matrix (Unit ⊕ₗ QRTailIdx ι) (Unit ⊕ₗ QRTailIdx ι) R := Matrix.reindex e e A
  have hSlice :
      A.submatrix
          (fun i : QRTailIdx ι => headTailEquiv.symm (Sum.inr i))
          (fun j : QRTailIdx ι => headTailEquiv.symm (Sum.inr j)) =
        Ablk.toBlocks₂₂ := by
    simpa [Ablk, e] using qr_headTailSlice_eq_tailBlock A
  have hA21 : Ablk.toBlocks₂₁ = 0 := by
    exact hA
  rcases (show HasQR Ablk.toBlocks₂₂ by rwa [hSlice] at hP) with
    ⟨⟨Q', R'⟩, hProp', hEq'⟩
  let Qblk : Matrix (Unit ⊕ₗ QRTailIdx ι) (Unit ⊕ₗ QRTailIdx ι) R :=
    fromBlocks (1 : Matrix Unit Unit R) 0 0 Q'
  let Rblk : Matrix (Unit ⊕ₗ QRTailIdx ι) (Unit ⊕ₗ QRTailIdx ι) R :=
    fromBlocks Ablk.toBlocks₁₁ Ablk.toBlocks₁₂ 0 R'
  have hEqA :
      A =
        (Matrix.reindex e.symm e.symm Qblk) *
        (Matrix.reindex e.symm e.symm Rblk) := by
    simpa [Qblk, Rblk, Ablk, e] using
      (MatDecompFormal.Components.lift_two_factor_from_zero_block21
        (A := A)
        (e := e)
        (subF₁ := Q')
        (subF₂ := R')
        hA21 hEq')
  refine ⟨(Matrix.reindex e.symm e.symm Qblk, Matrix.reindex e.symm e.symm Rblk), ⟨?_, ?_⟩, hEqA⟩
  · exact
      (isOrthogonalMatrix_reindex (e := e.symm) (Q := Qblk)).1
        (isOrthogonalMatrix_blockDiag_one hProp'.1)
  · have hRblk : IsUpperTriangular Rblk := by
      exact (isUpperTriangular_fromBlocks_lex_iff
        Ablk.toBlocks₁₁ Ablk.toBlocks₁₂ 0 R').2
          ⟨isUpperTriangular_of_subsingleton Ablk.toBlocks₁₁, hProp'.2, rfl⟩
    have hRreindexed : IsUpperTriangular ((Matrix.reindex e e) (Matrix.reindex e.symm e.symm Rblk)) := by
      simpa using hRblk
    exact
      (isUpperTriangular_reindex
        (e := e)
        (h_mono := headTailLexEquiv_strictMono (α := ι))
        (A := Matrix.reindex e.symm e.symm Rblk)).2 hRreindexed

end RecursiveLift

end MatDecompFormal.Instances

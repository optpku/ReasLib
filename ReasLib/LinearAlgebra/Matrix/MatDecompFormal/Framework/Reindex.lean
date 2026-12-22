/-
Copyright (c) 2026 Wanli Ma, Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Wanli Ma, Zichen Wang
Source: https://github.com/wl-ma/MatDecompFormal
-/
import Mathlib.Data.Matrix.Block
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.HeadTail

/-!
# Reindex

Thin helper lemmas around `Matrix.reindex` for block decompositions. No wrapper
structures are introduced here; callers work directly with `Equiv` and `OrderIso`.
-/

namespace MatDecompFormal.Framework

open Matrix

section Equiv

variable {ι ι₁ ι₂ κ κ₁ κ₂ R : Type*}

/-- The upper-left block of `reindex er ec A` equals the submatrix of `A` indexed by
`inl`-preimages under `er` and `ec`. -/
@[simp] lemma submatrix_inl_inl_eq_toBlocks₁₁
    (er : ι ≃ ι₁ ⊕ ι₂) (ec : κ ≃ κ₁ ⊕ κ₂) (A : Matrix ι κ R) :
    A.submatrix (fun i => er.symm (Sum.inl i)) (fun j => ec.symm (Sum.inl j)) =
      (Matrix.reindex er ec A).toBlocks₁₁ := by
  rfl

/-- The upper-right block of `reindex er ec A` equals the submatrix of `A` indexed by
`inl`-row and `inr`-column preimages. -/
@[simp] lemma submatrix_inl_inr_eq_toBlocks₁₂
    (er : ι ≃ ι₁ ⊕ ι₂) (ec : κ ≃ κ₁ ⊕ κ₂) (A : Matrix ι κ R) :
    A.submatrix (fun i => er.symm (Sum.inl i)) (fun j => ec.symm (Sum.inr j)) =
      (Matrix.reindex er ec A).toBlocks₁₂ := by
  rfl

/-- The lower-left block of `reindex er ec A` equals the submatrix indexed by
`inr`-row and `inl`-column preimages. -/
@[simp] lemma submatrix_inr_inl_eq_toBlocks₂₁
    (er : ι ≃ ι₁ ⊕ ι₂) (ec : κ ≃ κ₁ ⊕ κ₂) (A : Matrix ι κ R) :
    A.submatrix (fun i => er.symm (Sum.inr i)) (fun j => ec.symm (Sum.inl j)) =
      (Matrix.reindex er ec A).toBlocks₂₁ := by
  rfl

/-- The lower-right block of `reindex er ec A` equals the submatrix indexed by
`inr`-preimages under both `er` and `ec`. -/
@[simp] lemma submatrix_inr_inr_eq_toBlocks₂₂
    (er : ι ≃ ι₁ ⊕ ι₂) (ec : κ ≃ κ₁ ⊕ κ₂) (A : Matrix ι κ R) :
    A.submatrix (fun i => er.symm (Sum.inr i)) (fun j => ec.symm (Sum.inr j)) =
      (Matrix.reindex er ec A).toBlocks₂₂ := by
  rfl


/-- Composing two `reindex` operations is the same as reindexing by the composed equivalences. -/
@[simp] lemma reindex_reindex
    {ι' ι'' κ' κ'' : Type*}
    (er₁ : ι ≃ ι') (ec₁ : κ ≃ κ')
    (er₂ : ι' ≃ ι'') (ec₂ : κ' ≃ κ'')
    (A : Matrix ι κ R) :
    Matrix.reindex er₂ ec₂ (Matrix.reindex er₁ ec₁ A) =
      Matrix.reindex (er₁.trans er₂) (ec₁.trans ec₂) A := by
  ext i j
  rfl

/-- Reindexing a `fromBlocks` matrix by `sumToLexEquiv` yields the same block structure
typed in the lexicographic sum. -/
@[simp] lemma reindex_sumToLex_fromBlocks
    {ι₁ ι₂ κ₁ κ₂ R : Type*}
    (A₁₁ : Matrix ι₁ κ₁ R)
    (A₁₂ : Matrix ι₁ κ₂ R)
    (A₂₁ : Matrix ι₂ κ₁ R)
    (A₂₂ : Matrix ι₂ κ₂ R) :
    Matrix.reindex (sumToLexEquiv ι₁ ι₂) (sumToLexEquiv κ₁ κ₂)
      (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) =
    (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ : Matrix (ι₁ ⊕ₗ ι₂) (κ₁ ⊕ₗ κ₂) R) := by
  rfl

/-- If reindexing both axes of `A` by `e` gives `B`, reindexing `B` by `e.symm` recovers `A`. -/
lemma reindex_symm_eq_of_reindex_eq
    {α β : Type*} (e : α ≃ β) {A : Matrix α α R} {B : Matrix β β R}
    (h : Matrix.reindex e e A = B) :
    Matrix.reindex e.symm e.symm B = A := by
  rw [← h]
  ext i j
  simp [Matrix.reindex_apply]

end Equiv

section HeadTail

variable {R : Type*}

/-- Reindex both axes of `A` so that the minimum index is the singleton head
and all other indices form the tail. -/
noncomputable def headTailMatrix
    (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι R) : Matrix (Unit ⊕ TailIdx ι) (Unit ⊕ TailIdx ι) R :=
  Matrix.reindex (headTailEquiv (α := ι)) (headTailEquiv (α := ι)) A

/-- Pivot-ready branch: the head pivot is nonzero, so recurse on the Schur complement. -/
def headPivotReady
    (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] [Zero R]
    (A : Matrix ι ι R) : Prop :=
  A (headElem (α := ι)) (headElem (α := ι)) ≠ 0

/-- The one-entry matrix obtained by applying the supplied scalar inverse
operation to the head diagonal entry of `A`. -/
noncomputable def headPivotInv
    (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] [Inv R]
    (A : Matrix ι ι R) : Matrix Unit Unit R :=
  fun _ _ => (A (headElem (α := ι)) (headElem (α := ι)))⁻¹

/-- Lower-right head-tail slice used by the Hessenberg descent. -/
noncomputable def tailSlice
    (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι]
    {R : Type*} (A : Matrix ι ι R) :
    Matrix (TailIdx ι) (TailIdx ι) R :=
  A.submatrix
    (fun i : TailIdx ι => (headTailEquiv (α := ι)).symm (Sum.inr i))
    (fun j : TailIdx ι => (headTailEquiv (α := ι)).symm (Sum.inr j))

/-- The tail slice retains the entry at the corresponding original row and column. -/
theorem tailSlice_apply
    (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι]
    {R : Type*} (A : Matrix ι ι R) (i j : TailIdx ι) :
    tailSlice ι A i j = A (i : ι) (j : ι) := by
  change A ((headTailEquiv (α := ι)).symm (Sum.inr i))
    ((headTailEquiv (α := ι)).symm (Sum.inr j)) = A (i : ι) (j : ι)
  simp only [headTailEquiv_symm_apply_inr]

/-- The recursive tail slice is the lower-right head-tail block. -/
theorem tailSlice_eq_lowerRightBlock
    (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι]
    {R : Type*} (A : Matrix ι ι R) :
    tailSlice ι A =
      (headTailMatrix ι A).toBlocks₂₂ :=
  submatrix_inr_inr_eq_toBlocks₂₂ headTailEquiv headTailEquiv A

/-- The lexicographic split has the same tail submatrix as the plain split. -/
theorem toBlocks₂₂_headTailLex
    {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι R) :
    (Matrix.reindex (headTailLexEquiv (α := ι)) (headTailLexEquiv (α := ι)) A).toBlocks₂₂ =
      tailSlice ι A :=
  (tailSlice_eq_lowerRightBlock ι A).symm

/-- Lexicographic head-tail reindexing factors through the plain head-tail block view. -/
theorem headTailMatrix_reindex_sumToLex
    (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι]
    {R : Type*} (A : Matrix ι ι R) :
    Matrix.reindex (sumToLexEquiv Unit (TailIdx ι))
        (sumToLexEquiv Unit (TailIdx ι))
        (headTailMatrix ι A) =
      Matrix.reindex (headTailLexEquiv (α := ι)) (headTailLexEquiv (α := ι)) A := by
  simp [headTailMatrix, headTailLexEquiv]

/-- The lexicographic head-tail view is the block matrix of the plain head-tail blocks. -/
theorem headTailLex_fromBlocks
    (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι]
    {R : Type*} (A : Matrix ι ι R) :
    Matrix.reindex (headTailLexEquiv (α := ι)) (headTailLexEquiv (α := ι)) A =
      (fromBlocks
        (headTailMatrix ι A).toBlocks₁₁
        (headTailMatrix ι A).toBlocks₁₂
        (headTailMatrix ι A).toBlocks₂₁
        (headTailMatrix ι A).toBlocks₂₂ :
          Matrix (Unit ⊕ₗ TailIdx ι) (Unit ⊕ₗ TailIdx ι) R) := by
  rw [← headTailMatrix_reindex_sumToLex]
  rw [← reindex_sumToLex_fromBlocks]
  congr
  exact (fromBlocks_toBlocks (headTailMatrix ι A)).symm

end HeadTail

end MatDecompFormal.Framework

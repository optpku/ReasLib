/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Gauss.Details
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Hessenberg.Boundary
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Normal.Details

/-!
# UTV Decomposition Details

This file defines the UTV target predicate used by the rectangular descent
framework. The ordinary UTV middle factor is a genuine rectangular upper
trapezoidal matrix with respect to the finite row and column orders.
-/

universe u v

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

variable {m n : Type u}

/-- Universe-level generic triangular equivalence predicate. -/
def TriangularEquivalence_P {R : Type v} [Semiring R] (x : RectUniverse R) : Prop :=
  HasTriangularEquivalence x.A

/-- Two-sided rank-normal factorization of the matrix in the positive rectangular universe. -/
def TriangularEquivalence_P_sub {R : Type v} [Semiring R] (x_sub : PosRectUniverse R) :
    Prop :=
  TriangularEquivalence_P (x_sub : RectUniverse R)

/-- Coercion to the rectangular universe preserves the two-sided rank-normal factorization predicate. -/
@[simp] theorem triangularEquivalence_P_compat {R : Type v} [Semiring R]
    (x_sub : PosRectUniverse R) :
    TriangularEquivalence_P_sub x_sub ↔
      TriangularEquivalence_P (x_sub : RectUniverse R) :=
  Iff.rfl

/--
Rectangular upper-triangular/trapezoidal payload.

Entries strictly below the rectangular main diagonal vanish: a row whose order
rank is larger than the column rank cannot carry a nonzero entry.
-/
def IsRectangularUpperTriangular
    {R m n : Type*} [Zero R]
    [Fintype m] [LinearOrder m] [Fintype n] [LinearOrder n]
    (T : Matrix m n R) : Prop :=
  ∀ i j, finiteOrderRank n j < finiteOrderRank m i → T i j = 0

/-- Complex unitary UTV target for a rectangular matrix. -/
def HasUTV
    [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n ℂ) : Prop :=
  ∃ U : Matrix m m ℂ, ∃ V : Matrix n n ℂ, ∃ T : Matrix m n ℂ,
    IsUnitaryMatrix U ∧
    IsUnitaryMatrix V ∧
    IsRectangularUpperTriangular T ∧
    A = U * T * Vᴴ

/-- Universe-level UTV predicate used by the rectangular subtype driver. -/
def UTV_P (x : RectUniverse ℂ) : Prop :=
  HasUTV x.A

/-- Unitary UTV factorization of the matrix in the positive rectangular universe. -/
def UTV_P_sub (x_sub : PosRectUniverse ℂ) : Prop :=
  UTV_P (x_sub : RectUniverse ℂ)

/-- Coercion to the rectangular universe preserves the unitary UTV factorization predicate. -/
@[simp] theorem utv_P_compat (x_sub : PosRectUniverse ℂ) :
    UTV_P_sub x_sub ↔ UTV_P (x_sub : RectUniverse ℂ) :=
  Iff.rfl

/-- The zero matrix is rectangular upper triangular. -/
lemma isRectangularUpperTriangular_zero
    {R : Type*} [Zero R]
    [Fintype m] [LinearOrder m] [Fintype n] [LinearOrder n] :
    IsRectangularUpperTriangular (0 : Matrix m n R) := by
  intro i j hij
  simp

/-- Zero matrices have a trivial UTV decomposition. -/
theorem hasUTV_zero
    [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n] :
    HasUTV (0 : Matrix m n ℂ) := by
  refine ⟨1, 1, 0, isUnitaryMatrix_one, isUnitaryMatrix_one, ?_, ?_⟩
  · exact isRectangularUpperTriangular_zero
  · simp

/-- Base UTV witness for matrices with an empty row type. -/
theorem base_utv_empty_rows
    [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [IsEmpty m]
    (A : Matrix m n ℂ) :
    HasUTV A := by
  rw [gauss_matrix_eq_zero_of_isEmpty_rows A]
  exact hasUTV_zero

/-- Base UTV witness for matrices with an empty column type. -/
theorem base_utv_empty_cols
    [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [IsEmpty n]
    (A : Matrix m n ℂ) :
    HasUTV A := by
  rw [gauss_matrix_eq_zero_of_isEmpty_cols A]
  exact hasUTV_zero

/-- Transport a UTV witness across a two-sided unitary transformation. -/
theorem utv_transport_twoSidedUnitary
    [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (U : Matrix m m ℂ) (V : Matrix n n ℂ)
    (A B : Matrix m n ℂ)
    (hU : IsUnitaryMatrix U) (hV : IsUnitaryMatrix V)
    (hB : B = Uᴴ * A * V)
    (hUTV : HasUTV B) :
    HasUTV A := by
  rcases hUTV with ⟨UB, VB, T, hUB, hVB, hT, hEqB⟩
  refine ⟨U * UB, V * VB, T, isUnitaryMatrix_mul hU hUB,
    isUnitaryMatrix_mul hV hVB, hT, ?_⟩
  calc
    A = (U * Uᴴ) * A * (V * Vᴴ) := by
      simp [hU.2, hV.2]
    _ = U * (Uᴴ * A * V) * Vᴴ := by
      simp [Matrix.mul_assoc]
    _ = U * B * Vᴴ := by
      rw [← hB]
    _ = U * (UB * T * VBᴴ) * Vᴴ := by
      rw [hEqB]
    _ = (U * UB) * T * (V * VB)ᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp [Matrix.mul_assoc]

section Reindex

variable {m n : Type u}
variable [Fintype m] [DecidableEq m] [LinearOrder m]
variable [Fintype n] [DecidableEq n] [LinearOrder n]

omit [DecidableEq m] [DecidableEq n] in
/-- Strictly monotone reindexing preserves the rectangular upper-triangular shape. -/
theorem isRectangularUpperTriangular_reindex_strictMono
    {R : Type*} [Zero R]
    {m' n' : Type u}
    [Fintype m'] [LinearOrder m'] [Fintype n'] [LinearOrder n']
    (em : m ≃ m') (en : n ≃ n') (hem : StrictMono em) (hen : StrictMono en)
    {T : Matrix m n R} (hT : IsRectangularUpperTriangular T) :
    IsRectangularUpperTriangular (Matrix.reindex em en T) := by
  intro i j hij
  have hij' : finiteOrderRank n (en.symm j) < finiteOrderRank m (em.symm i) := by
    simpa [finiteOrderRank_equiv_symm em hem i,
      finiteOrderRank_equiv_symm en hen j] using hij
  simpa [Matrix.reindex_apply] using hT (em.symm i) (en.symm j) hij'

/-- Strictly monotone reindexing preserves UTV witnesses. -/
theorem utv_reindex_strictMono
    {m' n' : Type u}
    [Fintype m'] [DecidableEq m'] [LinearOrder m']
    [Fintype n'] [DecidableEq n'] [LinearOrder n']
    (em : m ≃ m') (en : n ≃ n') (hem : StrictMono em) (hen : StrictMono en)
    {A : Matrix m n ℂ} (hA : HasUTV A) :
    HasUTV (Matrix.reindex em en A) := by
  rcases hA with ⟨U, V, T, hU, hV, hT, hEq⟩
  refine ⟨Matrix.reindex em em U, Matrix.reindex en en V, Matrix.reindex em en T,
    isUnitaryMatrix_reindex em hU, isUnitaryMatrix_reindex en hV, ?_, ?_⟩
  · exact isRectangularUpperTriangular_reindex_strictMono em en hem hen hT
  · have hEq' := congrArg (Matrix.reindex em en) hEq
    simpa [Matrix.conjTranspose_reindex, Matrix.submatrix_mul_equiv, Matrix.mul_assoc] using hEq'

/-- The inverse of a strictly monotone equivalence of linear orders is strictly monotone. -/
lemma strictMono_symm_of_strictMono_equiv
    {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃ β) (he : StrictMono e) :
    StrictMono e.symm := by
  intro a b hab
  have h : e (e.symm a) < e (e.symm b) := by simpa using hab
  exact (he.lt_iff_lt).1 h

end Reindex

section BlockLift

open Sum.Lex

variable {m n : Type u}
variable [Fintype m] [DecidableEq m] [LinearOrder m]
variable [Fintype n] [DecidableEq n] [LinearOrder n]

omit [DecidableEq m] [DecidableEq n] in
/-- Adjoining a one-by-one head to a rectangular upper triangular matrix preserves
its shape when both off-diagonal blocks are zero and the indices are lexicographic. -/
theorem isRectangularUpperTriangular_fromBlocks_lowerLeft_zero
    {R : Type*} [Zero R]
    (T₁₁ : Matrix Unit Unit R) (T : Matrix m n R)
    (hT : IsRectangularUpperTriangular T) :
    IsRectangularUpperTriangular
      (Matrix.reindex (sumToLexEquiv Unit m) (sumToLexEquiv Unit n)
        (fromBlocks T₁₁ 0 0 T : Matrix (Unit ⊕ m) (Unit ⊕ n) R)) := by
  intro i j hij
  cases hi : ofLex i with
  | inl iu =>
      cases iu
      have i_eq : i = (Sum.inlₗ () : Unit ⊕ₗ m) := by
        rw [← toLex_ofLex i, hi]
      subst i
      rw [finiteOrderRank_sumLex_inl_unit] at hij
      exact (Nat.not_lt_zero _ hij).elim
  | inr ii =>
      have i_eq : i = (Sum.inrₗ ii : Unit ⊕ₗ m) := by
        rw [← toLex_ofLex i, hi]
      subst i
      cases hj : ofLex j with
      | inl ju =>
          cases ju
          rw [← toLex_ofLex j, hj]
          simp [Matrix.reindex_apply, sumToLexEquiv]
      | inr jj =>
          have j_eq : j = (Sum.inrₗ jj : Unit ⊕ₗ n) := by
            rw [← toLex_ofLex j, hj]
          subst j
          have hijTail : finiteOrderRank n jj < finiteOrderRank m ii := by
            rw [finiteOrderRank_sumLex_inr, finiteOrderRank_sumLex_inr] at hij
            omega
          simpa [Matrix.reindex_apply, sumToLexEquiv] using hT ii jj hijTail

/-- Lift a tail UTV witness through a lexicographic block diagonal head-tail matrix. -/
theorem utv_blockDiag_unit
    (σ : ℝ) {A : Matrix m n ℂ} (hA : HasUTV A) :
    HasUTV
      (Matrix.reindex (sumToLexEquiv Unit m) (sumToLexEquiv Unit n)
        (fromBlocks (Matrix.of fun _ _ : Unit => (σ : ℂ)) 0 0 A :
          Matrix (Unit ⊕ m) (Unit ⊕ n) ℂ)) := by
  rcases hA with ⟨U, V, T, hU, hV, hT, hEq⟩
  let Ublk : Matrix (Unit ⊕ₗ m) (Unit ⊕ₗ m) ℂ :=
    Matrix.reindex (sumToLexEquiv Unit m) (sumToLexEquiv Unit m)
      (fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 U :
        Matrix (Unit ⊕ m) (Unit ⊕ m) ℂ)
  let Vblk : Matrix (Unit ⊕ₗ n) (Unit ⊕ₗ n) ℂ :=
    Matrix.reindex (sumToLexEquiv Unit n) (sumToLexEquiv Unit n)
      (fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 V :
        Matrix (Unit ⊕ n) (Unit ⊕ n) ℂ)
  let Tblk : Matrix (Unit ⊕ₗ m) (Unit ⊕ₗ n) ℂ :=
    Matrix.reindex (sumToLexEquiv Unit m) (sumToLexEquiv Unit n)
      (fromBlocks (Matrix.of fun _ _ : Unit => (σ : ℂ)) 0 0 T :
        Matrix (Unit ⊕ m) (Unit ⊕ n) ℂ)
  refine ⟨Ublk, Vblk, Tblk, ?_, ?_, ?_, ?_⟩
  · exact isUnitaryMatrix_reindex (sumToLexEquiv Unit m)
      (isUnitaryMatrix_blockDiag_one hU)
  · exact isUnitaryMatrix_reindex (sumToLexEquiv Unit n)
      (isUnitaryMatrix_blockDiag_one hV)
  · exact isRectangularUpperTriangular_fromBlocks_lowerLeft_zero
      (fun _ _ : Unit => (σ : ℂ)) T hT
  · calc
      Matrix.reindex (sumToLexEquiv Unit m) (sumToLexEquiv Unit n)
          (fromBlocks (Matrix.of fun _ _ : Unit => (σ : ℂ)) 0 0 A :
            Matrix (Unit ⊕ m) (Unit ⊕ n) ℂ)
          = Matrix.reindex (sumToLexEquiv Unit m) (sumToLexEquiv Unit n)
              (fromBlocks (Matrix.of fun _ _ : Unit => (σ : ℂ)) 0 0 (U * T * Vᴴ) :
                Matrix (Unit ⊕ m) (Unit ⊕ n) ℂ) := by
        rw [hEq]
      _ = Ublk * Tblk * Vblkᴴ := by
        have hraw :
            (fromBlocks (Matrix.of fun _ _ : Unit => (σ : ℂ)) 0 0 (U * T * Vᴴ) :
              Matrix (Unit ⊕ m) (Unit ⊕ n) ℂ) =
                (fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 U :
                  Matrix (Unit ⊕ m) (Unit ⊕ m) ℂ) *
                  (fromBlocks (Matrix.of fun _ _ : Unit => (σ : ℂ)) 0 0 T :
                    Matrix (Unit ⊕ m) (Unit ⊕ n) ℂ) *
                  (fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 V :
                    Matrix (Unit ⊕ n) (Unit ⊕ n) ℂ)ᴴ := by
          ext i j
          cases i
          · cases j
            · simp [Matrix.fromBlocks_conjTranspose, fromBlocks_multiply,
                Matrix.mul_assoc]
            · simp [Matrix.fromBlocks_conjTranspose, fromBlocks_multiply,
                Matrix.mul_assoc]
          · cases j
            · simp [Matrix.fromBlocks_conjTranspose, fromBlocks_multiply,
                Matrix.mul_assoc]
            · simp [Matrix.fromBlocks_conjTranspose, fromBlocks_multiply,
                Matrix.mul_assoc]
        have hlex := congrArg
          (Matrix.reindex (sumToLexEquiv Unit m) (sumToLexEquiv Unit n)) hraw
        simpa [Ublk, Vblk, Tblk, Matrix.conjTranspose_reindex,
          Matrix.submatrix_mul_equiv, Matrix.mul_assoc] using hlex

/-- A matrix with a real scalar head and two zero off-diagonal blocks has a UTV
factorization if its lower-right block has a UTV factorization. -/
theorem utv_of_blockReady_reindex
    (A : Matrix (Unit ⊕ₗ m) (Unit ⊕ₗ n) ℂ)
    (σ : ℝ)
    (h₁₁ : A.toBlocks₁₁ = (fun _ _ : Unit => (σ : ℂ)))
    (h₁₂ : A.toBlocks₁₂ = 0) (h₂₁ : A.toBlocks₂₁ = 0)
    (hTail : HasUTV A.toBlocks₂₂) :
    HasUTV A := by
  have hA :
      A =
        Matrix.reindex (sumToLexEquiv Unit m) (sumToLexEquiv Unit n)
          (fromBlocks (Matrix.of fun _ _ : Unit => (σ : ℂ)) 0 0 A.toBlocks₂₂ :
            Matrix (Unit ⊕ m) (Unit ⊕ n) ℂ) := by
    exact (Matrix.ext_iff_blocks).2 ⟨h₁₁, h₁₂, h₂₁, rfl⟩
  rw [hA]
  exact utv_blockDiag_unit σ hTail

end BlockLift

end MatDecompFormal.Instances

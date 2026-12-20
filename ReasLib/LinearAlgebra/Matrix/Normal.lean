/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/

module

public import ReasLib.LinearAlgebra.Matrix.Unitary
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Normal matrices and unitary diagonalization

Normality and unitary diagonalizability of complex matrices are compatible with index changes,
unitary similarity, and block decomposition.
-/

public section

namespace MatDecompFormal.Instances

open Matrix

variable {ι : Type*}

/-- A complex square matrix is normal when its conjugate transpose commutes with it. -/
@[expose] def IsNormalMatrix [Fintype ι] (A : Matrix ι ι ℂ) : Prop :=
  Aᴴ * A = A * Aᴴ

/-- Adjoint commutation for a complex square matrix is star-normality. -/
theorem isNormalMatrix_iff_isStarNormal [Fintype ι] (A : Matrix ι ι ℂ) :
    IsNormalMatrix A ↔ IsStarNormal A := by
  rw [isStarNormal_iff]
  simp only [IsNormalMatrix, Commute, SemiconjBy, Matrix.star_eq_conjTranspose]

/-- A Hermitian complex square matrix commutes with its conjugate transpose. -/
lemma isNormalMatrix_of_isHermitian
    [Fintype ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    IsNormalMatrix A :=
  (isNormalMatrix_iff_isStarNormal A).2 hA.isSelfAdjoint.isStarNormal

/--
A complex square matrix is unitarily diagonalizable if it has the form `U * D * Uᴴ`
for a unitary matrix `U` and a diagonal matrix `D`.
-/
@[expose] def HasNormalSpectral [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : Prop :=
  ∃ U D : Matrix ι ι ℂ,
    IsUnitaryMatrix U ∧ D.IsDiag ∧ A = U * D * Uᴴ

/-- Simultaneously reindexing both witnesses transports a unitary diagonalization. -/
theorem normalSpectral_reindex
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {A : Matrix α α ℂ} (hA : HasNormalSpectral A) :
    HasNormalSpectral (Matrix.reindex e e A) := by
  rcases hA with ⟨U, D, hU, hD, hEq⟩
  refine ⟨Matrix.reindex e e U, Matrix.reindex e e D, ?_, ?_, ?_⟩
  · exact isUnitaryMatrix_reindex e hU
  · exact hD.submatrix e.symm.injective
  · have hEq' := congrArg (Matrix.reindex e e) hEq
    simpa [Matrix.conjTranspose_reindex, Matrix.submatrix_mul_equiv, Matrix.mul_assoc] using hEq'

/-- Simultaneously reindexing the rows and columns preserves normality. -/
lemma isNormalMatrix_reindex
    {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) {A : Matrix α α ℂ} (hA : IsNormalMatrix A) :
    IsNormalMatrix (Matrix.reindex e e A) := by
  have h := congrArg (Matrix.reindex e e) hA
  simpa [IsNormalMatrix, Matrix.conjTranspose_reindex, Matrix.submatrix_mul_equiv] using h

/-- If `Q` is unitary and `A` is normal, then `Qᴴ * A * Q` is normal. -/
lemma isNormalMatrix_unitarySimilarity [Fintype ι] [DecidableEq ι]
    {Q A : Matrix ι ι ℂ}
    (hQ : IsUnitaryMatrix Q) (hA : IsNormalMatrix A) :
    IsNormalMatrix (Qᴴ * A * Q) := by
  calc
    (Qᴴ * A * Q)ᴴ * (Qᴴ * A * Q)
        = Qᴴ * (Aᴴ * A) * Q := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      simp only [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Qᴴ (A * Q), hQ.2]
      simp
    _ = Qᴴ * (A * Aᴴ) * Q := by
      rw [hA]
    _ = (Qᴴ * A * Q) * (Qᴴ * A * Q)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      simp only [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Qᴴ (Aᴴ * Q), hQ.2]
      simp

/-- On a subsingleton index type, the identity and the input matrix witness unitary diagonalizability. -/
theorem base_normalSpectral_subsingleton
    [Fintype ι] [DecidableEq ι] [Subsingleton ι]
    (A : Matrix ι ι ℂ) :
    HasNormalSpectral A := by
  refine ⟨1, A, isUnitaryMatrix_one, Matrix.isDiag_of_subsingleton A, ?_⟩
  simp

/--
If `B = Qᴴ * A * Q` for unitary `Q`, a diagonalization of `B` with unitary factor `U`
gives a diagonalization of `A` with unitary factor `Q * U` and the same diagonal matrix.
-/
theorem normalSpectral_transport_unitarySimilarity
    [Fintype ι] [DecidableEq ι]
    (Q A B : Matrix ι ι ℂ)
    (hQ : IsUnitaryMatrix Q)
    (hB : B = Qᴴ * A * Q)
    (hSpec : HasNormalSpectral B) :
    HasNormalSpectral A := by
  rcases hSpec with ⟨U, D, hU, hD, hEq⟩
  refine ⟨Q * U, D, isUnitaryMatrix_mul hQ hU, hD, ?_⟩
  calc
    A = (Q * Qᴴ) * A * (Q * Qᴴ) := by
      simp [hQ.2]
    _ = Q * (Qᴴ * A * Q) * Qᴴ := by
      simp [Matrix.mul_assoc]
    _ = Q * B * Qᴴ := by
      rw [← hB]
    _ = Q * (U * D * Uᴴ) * Qᴴ := by
      rw [hEq]
    _ = (Q * U) * D * (Q * U)ᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp [Matrix.mul_assoc]

section BlockLift

variable {β : Type*} [Fintype β] [DecidableEq β]

omit [Fintype β] [DecidableEq β] in
private lemma isDiag_blockDiag_unit
    (lam : ℂ) {D : Matrix β β ℂ} (hD : D.IsDiag) :
    (fromBlocks (Matrix.of fun _ _ : Unit => lam) 0 0 D :
      Matrix (Unit ⊕ β) (Unit ⊕ β) ℂ).IsDiag := by
  have hHead : (Matrix.of (fun _ _ : Unit ↦ lam)).IsDiag :=
    Matrix.isDiag_of_subsingleton _
  exact Matrix.IsDiag.fromBlocks hHead hD

/-- Adjoining a scalar block to a unitarily diagonalizable matrix preserves unitary diagonalizability. -/
lemma normalSpectral_blockDiag_unit
    (lam : ℂ) {A : Matrix β β ℂ} (hA : HasNormalSpectral A) :
    HasNormalSpectral
      (fromBlocks (Matrix.of fun _ _ : Unit => lam) 0 0 A :
        Matrix (Unit ⊕ β) (Unit ⊕ β) ℂ) := by
  rcases hA with ⟨U, D, hU, hD, hEq⟩
  let Ublk : Matrix (Unit ⊕ β) (Unit ⊕ β) ℂ :=
    fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 U
  let Dblk : Matrix (Unit ⊕ β) (Unit ⊕ β) ℂ :=
    fromBlocks (Matrix.of fun _ _ : Unit => lam) 0 0 D
  refine ⟨Ublk, Dblk, ?_, ?_, ?_⟩
  · exact isUnitaryMatrix_blockDiag_one hU
  · exact isDiag_blockDiag_unit lam hD
  · calc
      (fromBlocks (Matrix.of fun _ _ : Unit => lam) 0 0 A :
          Matrix (Unit ⊕ β) (Unit ⊕ β) ℂ)
          = fromBlocks (Matrix.of fun _ _ : Unit => lam) 0 0 (U * D * Uᴴ) := by
        rw [hEq]
      _ = Ublk * Dblk * Ublkᴴ := by
        simp [Ublk, Dblk, Matrix.fromBlocks_conjTranspose, fromBlocks_multiply,
          Matrix.mul_assoc]

private lemma normalSpectral_fromBlocks_zero_offdiag
    (A₁₁ : Matrix Unit Unit ℂ) {A₂₂ : Matrix β β ℂ}
    (hA₂₂ : HasNormalSpectral A₂₂) :
    HasNormalSpectral
      (fromBlocks A₁₁ 0 0 A₂₂ :
        Matrix (Unit ⊕ β) (Unit ⊕ β) ℂ) := by
  have hA₁₁ : A₁₁ = fun _ _ : Unit => A₁₁ () () := by
    ext i j
    simp
  rw [hA₁₁]
  exact normalSpectral_blockDiag_unit (A₁₁ () ()) hA₂₂

/--
A matrix with a one-dimensional head block and zero off-diagonal blocks is unitarily
diagonalizable if its tail block is.
-/
lemma normalSpectral_of_blockReady_reindex
    (A : Matrix (Unit ⊕ β) (Unit ⊕ β) ℂ)
    (h₁₂ : A.toBlocks₁₂ = 0) (h₂₁ : A.toBlocks₂₁ = 0)
    (hTail : HasNormalSpectral A.toBlocks₂₂) :
    HasNormalSpectral A := by
  have hA :
      A =
        fromBlocks A.toBlocks₁₁ 0 0 A.toBlocks₂₂ := by
    exact (Matrix.ext_iff_blocks).2 ⟨rfl, h₁₂, h₂₁, rfl⟩
  rw [hA]
  exact normalSpectral_fromBlocks_zero_offdiag A.toBlocks₁₁ hTail

omit [DecidableEq β] in
/-- The tail of a normal matrix with a one-dimensional head and zero off-diagonal blocks is normal. -/
lemma isNormalMatrix_tail_of_zero_offdiag
    (A : Matrix (Unit ⊕ β) (Unit ⊕ β) ℂ)
    (hNormal : IsNormalMatrix A)
    (h₁₂ : A.toBlocks₁₂ = 0) (h₂₁ : A.toBlocks₂₁ = 0) :
    IsNormalMatrix A.toBlocks₂₂ := by
  have hA :
      A =
        fromBlocks A.toBlocks₁₁ 0 0 A.toBlocks₂₂ := by
    exact (Matrix.ext_iff_blocks).2 ⟨rfl, h₁₂, h₂₁, rfl⟩
  rw [hA] at hNormal
  have h := congrArg Matrix.toBlocks₂₂ hNormal
  simpa [IsNormalMatrix, Matrix.fromBlocks_conjTranspose, fromBlocks_multiply] using h

end BlockLift

end MatDecompFormal.Instances

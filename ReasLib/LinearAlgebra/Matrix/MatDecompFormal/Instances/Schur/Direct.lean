/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
-/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Lifting.LowLevel
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Properties.Reindex
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Reductions.Submatrix
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Schur.Strategy

/-!
# Algebraic and Unitary Schur Direct Hooks

This file packages the proof-side hooks for the Schur strategies.  The
algebraic hooks use arbitrary invertible similarities; the unitary hooks are
separate and preserve unitary witnesses throughout transport and block lift.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Components
open MatDecompFormal.Components.Reductions
open MatDecompFormal.Components.Properties
open MatDecompFormal.Abstractions
open MatDecompFormal.Framework

/-- Transport a Schur witness backward across an invertible similarity. -/
theorem schur_transport_similarity
    {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {P A B : Matrix ι ι K}
    (hP : InvertibleMatrix P)
    (hB : B = P⁻¹ * A * P)
    (hSchurB : HasSchur B) :
    HasSchur A := by
  rcases hSchurB with ⟨S, T, hS, hT, hBT⟩
  refine ⟨P * S, T, ?_, hT, ?_⟩
  · exact hP.mul hS
  · have hPdet : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP
    calc
      A = (P * P⁻¹) * A * (P * P⁻¹) := by
        simp [P.mul_nonsing_inv hPdet]
      _ = P * B * P⁻¹ := by
        rw [hB]
        simp only [Matrix.mul_assoc]
      _ = P * (S * T * S⁻¹) * P⁻¹ := by
        rw [hBT]
      _ = (P * S) * T * (P * S)⁻¹ := by
        rw [Matrix.mul_inv_rev]
        simp [Matrix.mul_assoc]

/-- Transport a unitary Schur witness backward across a unitary similarity. -/
theorem unitarySchur_transport_unitarySimilarity
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {Q A B : Matrix ι ι ℂ}
    (hQ : IsUnitaryMatrix Q)
    (hB : B = Qᴴ * A * Q)
    (hSchurB : HasUnitarySchur B) :
    HasUnitarySchur A := by
  rcases hSchurB with ⟨U, T, hU, hT, hBT⟩
  refine ⟨Q * U, T, isUnitaryMatrix_mul hQ hU, hT, ?_⟩
  calc
    A = (Q * Qᴴ) * A * (Q * Qᴴ) := by
      simp [hQ.2]
    _ = Q * (Qᴴ * A * Q) * Qᴴ := by
      simp [Matrix.mul_assoc]
    _ = Q * B * Qᴴ := by
      rw [← hB]
    _ = Q * (U * T * Uᴴ) * Qᴴ := by
      rw [hBT]
    _ = (Q * U) * T * (Q * U)ᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp [Matrix.mul_assoc]

/-- Simultaneously reindexing rows and columns by an equivalence preserves invertibility. -/
lemma invertibleMatrix_reindex
    {K α β : Type*} [Field K]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {P : Matrix α α K} (hP : InvertibleMatrix P) :
    InvertibleMatrix (Matrix.reindex e e P) := by
  exact (Matrix.isUnit_submatrix_equiv e.symm e.symm).2 hP

/-- Adjoining a one-dimensional identity block to an invertible matrix gives an
invertible block diagonal matrix indexed by the ordinary sum. -/
lemma invertibleMatrix_blockDiag_one_plain
    {K β : Type*} [Field K] [Fintype β] [DecidableEq β]
    {P : Matrix β β K} (hP : InvertibleMatrix P) :
    InvertibleMatrix
      (fromBlocks (1 : Matrix Unit Unit K) 0 0 P :
        Matrix (Unit ⊕ β) (Unit ⊕ β) K) := by
  exact Matrix.isUnit_fromBlocks_zero₂₁.2 ⟨isUnit_one, hP⟩

/-- Adjoining a one-dimensional identity block to a unitary matrix gives a unitary
block diagonal matrix indexed by the lexicographic sum. -/
lemma isUnitaryMatrix_blockDiag_one_lex
    {β : Type*} [Fintype β] [DecidableEq β]
    {Q : Matrix β β ℂ} (hQ : IsUnitaryMatrix Q) :
    IsUnitaryMatrix
      (fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 Q :
        Matrix (Unit ⊕ₗ β) (Unit ⊕ₗ β) ℂ) := by
  let s : Unit ⊕ β ≃ Unit ⊕ₗ β := sumToLexEquiv Unit β
  have hplain :
      IsUnitaryMatrix
        (fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 Q :
          Matrix (Unit ⊕ β) (Unit ⊕ β) ℂ) :=
    isUnitaryMatrix_blockDiag_one hQ
  have hreindex :
      Matrix.reindex s s
        (fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 Q :
          Matrix (Unit ⊕ β) (Unit ⊕ β) ℂ) =
        (fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 Q :
          Matrix (Unit ⊕ₗ β) (Unit ⊕ₗ β) ℂ) := by
    exact reindex_sumToLex_fromBlocks
      (A₁₁ := (1 : Matrix Unit Unit ℂ)) (A₁₂ := 0) (A₂₁ := 0) (A₂₂ := Q)
  rw [← hreindex]
  exact isUnitaryMatrix_reindex s hplain

/-- Adjoining a one-dimensional identity block to an invertible matrix gives an
invertible block diagonal matrix indexed by the lexicographic sum. -/
lemma invertibleMatrix_blockDiag_one
    {K β : Type*} [Field K] [Fintype β] [DecidableEq β]
    {P : Matrix β β K} (hP : InvertibleMatrix P) :
    InvertibleMatrix
      (fromBlocks (1 : Matrix Unit Unit K) 0 0 P :
        Matrix (Unit ⊕ₗ β) (Unit ⊕ₗ β) K) := by
  let s : Unit ⊕ β ≃ Unit ⊕ₗ β := sumToLexEquiv Unit β
  have hplain :
      InvertibleMatrix
        (fromBlocks (1 : Matrix Unit Unit K) 0 0 P :
          Matrix (Unit ⊕ β) (Unit ⊕ β) K) :=
    invertibleMatrix_blockDiag_one_plain hP
  have hreindex :
      Matrix.reindex s s
        (fromBlocks (1 : Matrix Unit Unit K) 0 0 P :
          Matrix (Unit ⊕ β) (Unit ⊕ β) K) =
        (fromBlocks (1 : Matrix Unit Unit K) 0 0 P :
          Matrix (Unit ⊕ₗ β) (Unit ⊕ₗ β) K) := by
    exact reindex_sumToLex_fromBlocks
      (A₁₁ := (1 : Matrix Unit Unit K)) (A₁₂ := 0) (A₂₁ := 0) (A₂₂ := P)
  rw [← hreindex]
  exact invertibleMatrix_reindex s hplain

/-- On the ordinary sum of a singleton and a linear order, a block matrix with
an upper triangular tail and zero lower-left block is upper triangular. -/
lemma isUpperTriangular_schurBlock_plain
    {K β : Type*} [Zero K] [LinearOrder β]
    (A₁₁ : Matrix Unit Unit K) (A₁₂ : Matrix Unit β K)
    {T : Matrix β β K} (hT : IsUpperTriangular T) :
    IsUpperTriangular
      (fromBlocks A₁₁ A₁₂ 0 T : Matrix (Unit ⊕ β) (Unit ⊕ β) K) := by
  dsimp [IsUpperTriangular, BlockTriangular] at hT ⊢
  intro i j hij
  rcases i with (_ | i)
  · rcases j with (_ | j)
    · simpa using hij
    · exfalso
      exact Sum.not_inr_lt_inl hij
  · rcases j with (_ | j)
    · simp
    · exact hT (Sum.inr_lt_inr_iff.mp hij)

/-- A Schur witness for the trailing block of a Schur-ready matrix over a field
lifts to a Schur witness for the full matrix. -/
theorem schur_lift_from_ready
    {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι K)
    (hready : SchurDescentReady K ι A)
    (hTail : HasSchur
      ((Matrix.reindex (headTailEquiv (α := ι)) (headTailEquiv (α := ι)) A).toBlocks₂₂)) :
    HasSchur A := by
  classical
  let e0 : ι ≃ Unit ⊕ SchurTailIdx ι := headTailEquiv (α := ι)
  let s : Unit ⊕ SchurTailIdx ι ≃ Unit ⊕ₗ SchurTailIdx ι :=
    sumToLexEquiv Unit (SchurTailIdx ι)
  let e : ι ≃ Unit ⊕ₗ SchurTailIdx ι := headTailLexEquiv (α := ι)
  let Aplain : Matrix (Unit ⊕ SchurTailIdx ι) (Unit ⊕ SchurTailIdx ι) K :=
    Matrix.reindex e0 e0 A
  let Ablk : Matrix (Unit ⊕ₗ SchurTailIdx ι) (Unit ⊕ₗ SchurTailIdx ι) K :=
    Matrix.reindex e e A
  have hAblk : Matrix.reindex s s Aplain = Ablk := by
    simpa [Aplain, Ablk, e0, e, s, headTailLexEquiv] using
      (reindex_reindex e0 e0 s s A)
  have hA21 : Ablk.toBlocks₂₁ = 0 := by
    have hplain : Aplain.toBlocks₂₁ = 0 := by
      simpa [SchurDescentReady, Aplain, e0] using hready
    have hconv := congrArg Matrix.toBlocks₂₁ hAblk
    rw [← hconv]
    exact hplain
  have hA22blk : Aplain.toBlocks₂₂ = Ablk.toBlocks₂₂ := by
    exact congrArg Matrix.toBlocks₂₂ hAblk
  rcases (show HasSchur Ablk.toBlocks₂₂ by
      simpa [Aplain] using hA22blk ▸ hTail) with
    ⟨P', T', hP', hT', hEq'⟩
  let Pblk : Matrix (Unit ⊕ₗ SchurTailIdx ι) (Unit ⊕ₗ SchurTailIdx ι) K :=
    fromBlocks (1 : Matrix Unit Unit K) 0 0 P'
  let Tblk : Matrix (Unit ⊕ₗ SchurTailIdx ι) (Unit ⊕ₗ SchurTailIdx ι) K :=
    fromBlocks Ablk.toBlocks₁₁ (Ablk.toBlocks₁₂ * P') 0 T'
  have hPblk : InvertibleMatrix Pblk := by
    exact invertibleMatrix_blockDiag_one (β := SchurTailIdx ι) hP'
  have hPdet : IsUnit P'.det := P'.isUnit_iff_isUnit_det.mp hP'
  have hPblk_inv :
      Pblk⁻¹ =
        (fromBlocks (1 : Matrix Unit Unit K) 0 0 P'⁻¹ :
          Matrix (Unit ⊕ₗ SchurTailIdx ι) (Unit ⊕ₗ SchurTailIdx ι) K) := by
    apply Matrix.inv_eq_right_inv
    have hPlain : fromBlocks (1 : Matrix Unit Unit K) 0 0 P' *
        fromBlocks (1 : Matrix Unit Unit K) 0 0 P'⁻¹ = 1 := by
      simp [Matrix.fromBlocks_multiply, P'.mul_nonsing_inv hPdet]
    exact hPlain
  have hA22 : Ablk.toBlocks₂₂ = P' * T' * P'⁻¹ := by
    simpa using hEq'
  have hAblkEq : Ablk = Pblk * Tblk * Pblk⁻¹ := by
    have hfrom :
        Ablk =
          (fromBlocks Ablk.toBlocks₁₁ Ablk.toBlocks₁₂ 0 Ablk.toBlocks₂₂ :
            Matrix (Unit ⊕ₗ SchurTailIdx ι) (Unit ⊕ₗ SchurTailIdx ι) K) := by
      calc
        Ablk =
            (fromBlocks Ablk.toBlocks₁₁ Ablk.toBlocks₁₂ Ablk.toBlocks₂₁ Ablk.toBlocks₂₂ :
              Matrix (Unit ⊕ₗ SchurTailIdx ι) (Unit ⊕ₗ SchurTailIdx ι) K) := by
              exact (fromBlocks_toBlocks Ablk).symm
        _ = (fromBlocks Ablk.toBlocks₁₁ Ablk.toBlocks₁₂ 0 Ablk.toBlocks₂₂ :
              Matrix (Unit ⊕ₗ SchurTailIdx ι) (Unit ⊕ₗ SchurTailIdx ι) K) := by
              rw [hA21]
    rw [hfrom, hA22, hPblk_inv]
    have htop : Ablk.toBlocks₁₂ * P' * P'⁻¹ = Ablk.toBlocks₁₂ :=
      P'.mul_nonsing_inv_cancel_right Ablk.toBlocks₁₂ hPdet
    have hPlain : fromBlocks Ablk.toBlocks₁₁ Ablk.toBlocks₁₂ 0 (P' * T' * P'⁻¹) =
        fromBlocks (1 : Matrix Unit Unit K) 0 0 P' *
          fromBlocks Ablk.toBlocks₁₁ (Ablk.toBlocks₁₂ * P') 0 T' *
          fromBlocks (1 : Matrix Unit Unit K) 0 0 P'⁻¹ := by
      simp [Matrix.fromBlocks_multiply, htop]
    exact hPlain
  let P : Matrix ι ι K := Matrix.reindex e.symm e.symm Pblk
  let T : Matrix ι ι K := Matrix.reindex e.symm e.symm Tblk
  refine ⟨P, T, ?_, ?_, ?_⟩
  · exact invertibleMatrix_reindex e.symm hPblk
  · have hTblk : IsUpperTriangular Tblk := by
      exact Matrix.blockTriangular_fromBlocks_sumLex _
        (Matrix.BlockTriangular.of_subsingleton Ablk.toBlocks₁₁ id) hT'
    exact
      (isUpperTriangular_reindex
        (e := e)
        (h_mono := headTailLexEquiv_strictMono (α := ι))
        (A := T)).2
        (by simpa [T] using hTblk)
  · have hback := congrArg (Matrix.reindex e.symm e.symm) hAblkEq
    simpa [P, T, Ablk, Matrix.submatrix_mul_equiv, Matrix.inv_reindex, Matrix.mul_assoc] using hback

/-- Lift a tail unitary Schur witness through a Schur-ready head-tail block. -/
theorem unitarySchur_lift_from_ready
    {ι : Type*}
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι ℂ)
    (hready : SchurDescentReady ℂ ι A)
    (hTail : HasUnitarySchur
      ((Matrix.reindex (headTailEquiv (α := ι)) (headTailEquiv (α := ι)) A).toBlocks₂₂)) :
    HasUnitarySchur A := by
  classical
  let e0 : ι ≃ Unit ⊕ SchurTailIdx ι := headTailEquiv (α := ι)
  let s : Unit ⊕ SchurTailIdx ι ≃ Unit ⊕ₗ SchurTailIdx ι :=
    sumToLexEquiv Unit (SchurTailIdx ι)
  let e : ι ≃ Unit ⊕ₗ SchurTailIdx ι := headTailLexEquiv (α := ι)
  let Aplain : Matrix (Unit ⊕ SchurTailIdx ι) (Unit ⊕ SchurTailIdx ι) ℂ :=
    Matrix.reindex e0 e0 A
  let Ablk : Matrix (Unit ⊕ₗ SchurTailIdx ι) (Unit ⊕ₗ SchurTailIdx ι) ℂ :=
    Matrix.reindex e e A
  have hAblk : Matrix.reindex s s Aplain = Ablk := by
    simpa [Aplain, Ablk, e0, e, s, headTailLexEquiv] using
      (reindex_reindex e0 e0 s s A)
  have hA21 : Ablk.toBlocks₂₁ = 0 := by
    have hplain : Aplain.toBlocks₂₁ = 0 := by
      simpa [SchurDescentReady, Aplain, e0] using hready
    have hconv := congrArg Matrix.toBlocks₂₁ hAblk
    rw [← hconv]
    exact hplain
  have hA22blk : Aplain.toBlocks₂₂ = Ablk.toBlocks₂₂ := by
    exact congrArg Matrix.toBlocks₂₂ hAblk
  rcases (show HasUnitarySchur Ablk.toBlocks₂₂ by
      simpa [Aplain] using hA22blk ▸ hTail) with
    ⟨Q', T', hQ', hT', hEq'⟩
  let Qblk : Matrix (Unit ⊕ₗ SchurTailIdx ι) (Unit ⊕ₗ SchurTailIdx ι) ℂ :=
    fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 Q'
  let Tblk : Matrix (Unit ⊕ₗ SchurTailIdx ι) (Unit ⊕ₗ SchurTailIdx ι) ℂ :=
    fromBlocks Ablk.toBlocks₁₁ (Ablk.toBlocks₁₂ * Q') 0 T'
  have hQblk : IsUnitaryMatrix Qblk := by
    exact isUnitaryMatrix_blockDiag_one_lex (β := SchurTailIdx ι) hQ'
  have hA22 : Ablk.toBlocks₂₂ = Q' * T' * Q'ᴴ := by
    simpa using hEq'
  have hAblkEq : Ablk = Qblk * Tblk * Qblkᴴ := by
    have hfrom :
        Ablk =
          (fromBlocks Ablk.toBlocks₁₁ Ablk.toBlocks₁₂ 0 Ablk.toBlocks₂₂ :
            Matrix (Unit ⊕ₗ SchurTailIdx ι) (Unit ⊕ₗ SchurTailIdx ι) ℂ) := by
      calc
        Ablk =
            (fromBlocks Ablk.toBlocks₁₁ Ablk.toBlocks₁₂ Ablk.toBlocks₂₁ Ablk.toBlocks₂₂ :
              Matrix (Unit ⊕ₗ SchurTailIdx ι) (Unit ⊕ₗ SchurTailIdx ι) ℂ) := by
              exact (fromBlocks_toBlocks Ablk).symm
        _ = (fromBlocks Ablk.toBlocks₁₁ Ablk.toBlocks₁₂ 0 Ablk.toBlocks₂₂ :
              Matrix (Unit ⊕ₗ SchurTailIdx ι) (Unit ⊕ₗ SchurTailIdx ι) ℂ) := by
              rw [hA21]
    have htop : Ablk.toBlocks₁₂ * Q' * Q'ᴴ = Ablk.toBlocks₁₂ := by
      calc
        Ablk.toBlocks₁₂ * Q' * Q'ᴴ = Ablk.toBlocks₁₂ * (Q' * Q'ᴴ) := by
          rw [Matrix.mul_assoc]
        _ = Ablk.toBlocks₁₂ := by
          simp [hQ'.2]
    have hQblk_conj :
        Qblkᴴ =
          (fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 Q'ᴴ :
            Matrix (Unit ⊕ₗ SchurTailIdx ι) (Unit ⊕ₗ SchurTailIdx ι) ℂ) := by
      ext i j
      rcases i with (_ | i)
      · rcases j with (_ | j) <;> simp [Qblk, Matrix.conjTranspose_apply]
      · rcases j with (_ | j) <;> simp [Qblk, Matrix.conjTranspose_apply]
    rw [hfrom, hA22, hQblk_conj]
    have hPlain : fromBlocks Ablk.toBlocks₁₁ Ablk.toBlocks₁₂ 0 (Q' * T' * Q'ᴴ) =
        fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 Q' *
          fromBlocks Ablk.toBlocks₁₁ (Ablk.toBlocks₁₂ * Q') 0 T' *
          fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 Q'ᴴ := by
      simp [Matrix.fromBlocks_multiply, htop]
    exact hPlain
  let Q : Matrix ι ι ℂ := Matrix.reindex e.symm e.symm Qblk
  let T : Matrix ι ι ℂ := Matrix.reindex e.symm e.symm Tblk
  refine ⟨Q, T, ?_, ?_, ?_⟩
  · exact isUnitaryMatrix_reindex e.symm hQblk
  · have hTblk : IsUpperTriangular Tblk := by
      exact Matrix.blockTriangular_fromBlocks_sumLex _
        (Matrix.BlockTriangular.of_subsingleton Ablk.toBlocks₁₁ id) hT'
    exact
      (isUpperTriangular_reindex
        (e := e)
        (h_mono := headTailLexEquiv_strictMono (α := ι))
        (A := T)).2
        (by simpa [T] using hTblk)
  · have hback := congrArg (Matrix.reindex e.symm e.symm) hAblkEq
    simpa [Q, T, Ablk, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_reindex,
      Matrix.mul_assoc] using hback

/-- The explicit lift law used to construct proof data for the Schur strategy
driven by the given invertible-similarity step oracle over a field. -/
structure SchurDescentHooks
    (K : Type u) [Field K]
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        SchurStepOracle K ι) where
  lift :
    SquareStrategyLiftType Schur_P (schur_strategy_core K oracle)

/-- The lift law for the oracle-driven Schur strategy over a field, obtained by
extending the tail witness across the leading block. -/
noncomputable def schur_lift_hook
    (K : Type u) [Field K]
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        SchurStepOracle K ι) :
    SquareStrategyLiftType Schur_P (schur_strategy_core K oracle) := by
  intro ι fι dι oι nι A hA hTail
  exact schur_lift_from_ready A hA hTail

/-- Bundle the head-tail lift law for the given Schur step oracle over a field. -/
noncomputable def schur_descent_hooks
    (K : Type u) [Field K]
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        SchurStepOracle K ι) :
    SchurDescentHooks K oracle where
  lift := schur_lift_hook K oracle

/-- The explicit lift law used to construct proof data for the complex Schur
strategy driven by the given unitary-similarity step oracle. -/
structure UnitarySchurDescentHooks
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        UnitarySchurStepOracle ι) where
  lift :
    SquareStrategyLiftType UnitarySchur_P (unitary_schur_strategy_core oracle)

/-- The lift law for the oracle-driven unitary Schur strategy, obtained by
extending the tail witness by a unitary block diagonal similarity. -/
noncomputable def unitary_schur_lift_hook
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        UnitarySchurStepOracle ι) :
    SquareStrategyLiftType UnitarySchur_P (unitary_schur_strategy_core oracle) := by
  intro ι fι dι oι nι A hA hTail
  exact unitarySchur_lift_from_ready A hA hTail

/-- Bundle the unitary head-tail lift law for the given unitary Schur step oracle. -/
noncomputable def unitary_schur_descent_hooks
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        UnitarySchurStepOracle ι) :
    UnitarySchurDescentHooks oracle where
  lift := unitary_schur_lift_hook oracle

/-- Transport unitary Schur witnesses backward through identity and unitary
similarity steps of the given strategy. -/
noncomputable def unitary_schur_transport_hook
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        UnitarySchurStepOracle ι) :
    SquareStrategyTransportType UnitarySchur_P (unitary_schur_strategy_core oracle) := by
  intro ι fι dι oι nι A B hrel hPB
  rcases hrel with hBA | hBA
  · subst B
    exact hPB
  · rcases hBA with ⟨t, rfl⟩
    exact unitarySchur_transport_unitarySimilarity t.2 rfl hPB

/-- Transport Schur witnesses backward through identity and invertible similarity
steps of the given strategy over a field. -/
noncomputable def schur_transport_hook
    (K : Type u) [Field K]
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        SchurStepOracle K ι) :
    SquareStrategyTransportType Schur_P (schur_strategy_core K oracle) := by
  intro ι fι dι oι nι A B hrel hPB
  rcases hrel with hBA | hBA
  · subst B
    exact hPB
  · rcases hBA with ⟨t, rfl⟩
    exact schur_transport_similarity t.2 rfl hPB

/-- Combine backward Schur transport over a field with the supplied lift law to
obtain proof data for the given oracle-driven strategy. -/
noncomputable def schur_strategy_proof
    (K : Type u) [Field K]
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        SchurStepOracle K ι)
    (hooks : SchurDescentHooks K oracle) :
    SquareStrategyProofData K Schur_P (schur_strategy_core K oracle) where
  transport := schur_transport_hook K oracle
  lift := hooks.lift

/-- Combine backward unitary Schur transport with the supplied unitary lift law
to obtain proof data for the given oracle-driven strategy. -/
noncomputable def unitary_schur_strategy_proof
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        UnitarySchurStepOracle ι)
    (hooks : UnitarySchurDescentHooks oracle) :
    SquareStrategyProofData ℂ UnitarySchur_P (unitary_schur_strategy_core oracle) where
  transport := unitary_schur_transport_hook oracle
  lift := hooks.lift

end MatDecompFormal.Instances

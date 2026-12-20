/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import ReasLib.LinearAlgebra.Matrix.Conjugation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import ReasLib.Analysis.Matrix.OrderedSpectrum

/-!
# Eigenvalue interlacing for rank-one updates

A real symmetric matrix `A` remains symmetric after the update
`A + σ uuᵀ`. The sign of `σ` determines the direction of monotonicity,
and adjacent ordered eigenvalues give the other side of the interlacing
bounds through the rank of the perturbation. In an eigenbasis the update becomes a diagonal matrix plus an
outer product, with the same characteristic polynomial as the update
in the original basis.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 1.
-/

public section

open scoped InnerProductSpace MatrixOrder

namespace Matrix.IsHermitian

/-- A real rank-one self-update of a Hermitian matrix is Hermitian. -/
theorem add_smul_vecMulVec_self
    {n : Type*} [Finite n] {A : Matrix n n ℝ} (hA : A.IsHermitian) (σ : ℝ) (u : n → ℝ) :
    (A + σ • Matrix.vecMulVec u u).IsHermitian := by
  simpa using hA.add
    ((Matrix.posSemidef_vecMulVec_self_star u).isHermitian.smul
      (show IsSelfAdjoint σ by simp [IsSelfAdjoint]))

section

/-- Conjugating a real rank-one self-update by a unitary matrix on the right and its
adjoint on the left applies the adjoint to the update vector. -/
private theorem conjStarAlgAut_rankOneSelfUpdate
    {n : Type*} [Fintype n] [DecidableEq n] (Q : Matrix.unitaryGroup n ℝ) (σ : ℝ)
    (u : n → ℝ) :
    (star (Q : Matrix n n ℝ)) * (σ • Matrix.vecMulVec u u) * Q =
      σ • Matrix.vecMulVec ((star (Q : Matrix n n ℝ)) *ᵥ u)
        ((star (Q : Matrix n n ℝ)) *ᵥ u) := by
  -- Rewrite the rank-one term by matrix multiplication, then identify the transported row vector
  -- with the same `mulVec`.
  have hRow :
      u ᵥ* (Q : Matrix n n ℝ) = (star (Q : Matrix n n ℝ)) *ᵥ u := by
    ext i
    simp_rw [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.star_apply]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [star_trivial, mul_comm]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hRow]

/-- Conjugating the rank-one update by the eigenbasis of `A`
turns `A` into a diagonal matrix and transports the update vector accordingly. -/
private theorem eigenbasisRankOneUpdateModel
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (σ : ℝ)
    (u : Fin n → ℝ) :
    (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *
        (A + σ • Matrix.vecMulVec u u) *
        hA.eigenvectorUnitary =
      Matrix.diagonal hA.eigenvalues +
        σ •
          Matrix.vecMulVec
            ((star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *ᵥ u)
            ((star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *ᵥ u) := by
  -- The spectral theorem handles `A`, and the update term follows from the previous transport
  -- lemma.
  have hDiag :
      (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) * A *
          hA.eigenvectorUnitary =
        Matrix.diagonal hA.eigenvalues := by
    simpa [Unitary.conjStarAlgAut_apply] using hA.conjStarAlgAut_star_eigenvectorUnitary
  have hUpdate :
      (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *
            (σ • Matrix.vecMulVec u u) *
            hA.eigenvectorUnitary =
        σ •
          Matrix.vecMulVec
            ((star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *ᵥ u)
            ((star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *ᵥ u) := by
    simpa using conjStarAlgAut_rankOneSelfUpdate hA.eigenvectorUnitary σ u
  rw [Matrix.mul_add, Matrix.add_mul]
  rw [hDiag, hUpdate]

/-- The explicit eigenbasis model has the same characteristic
polynomial as the original rank-one update. -/
private theorem eigenbasisRankOneUpdateCharpoly
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (σ : ℝ)
    (u : Fin n → ℝ) :
    (A + σ • Matrix.vecMulVec u u).charpoly =
      (Matrix.diagonal hA.eigenvalues +
          σ •
            Matrix.vecMulVec
              ((star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *ᵥ u)
              ((star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *ᵥ u)).charpoly := by
  rw [← eigenbasisRankOneUpdateModel (hA := hA) (σ := σ) (u := u)]
  exact (Matrix.charpoly_conj_of_mul_eq_one (Unitary.coe_mul_star_self hA.eigenvectorUnitary)).symm

/-- Reindexing a diagonal-plus-rank-one model permutes both
the diagonal data and the update vector in the expected way. -/
private theorem reindexDiagonalAddSmulVecMulVec
    {m l : Type*} [DecidableEq m] [DecidableEq l] (e : m ≃ l) (d : m → ℝ) (v : l → ℝ)
    (σ : ℝ) :
    Matrix.reindex e e (Matrix.diagonal d + σ • Matrix.vecMulVec (v ∘ e) (v ∘ e)) =
      Matrix.diagonal (d ∘ e.symm) + σ • Matrix.vecMulVec v v := by
  -- Reindexing composes both the diagonal entries and the rank-one vector with the same
  -- permutation.
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.reindex_apply, Matrix.vecMulVec_apply]
  · simp [Matrix.reindex_apply, Matrix.vecMulVec_apply, hij]

/-- After reindexing by the hidden cardinality equivalence,
the eigenbasis diagonal model is written directly in ordered `eigenvalues₀` coordinates. -/
private theorem orderedEigenbasisRankOneUpdateCharpoly
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (σ : ℝ)
    (u : Fin n → ℝ) :
    let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    let v := (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *ᵥ u
    let w : Fin (Fintype.card (Fin n)) → ℝ := v ∘ e
    (A + σ • Matrix.vecMulVec u u).charpoly =
      (Matrix.diagonal hA.eigenvalues₀ + σ • Matrix.vecMulVec w w).charpoly := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let v := (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *ᵥ u
  let w : Fin (Fintype.card (Fin n)) → ℝ := v ∘ e
  have hPublic :
      (A + σ • Matrix.vecMulVec u u).charpoly =
        (Matrix.diagonal hA.eigenvalues + σ • Matrix.vecMulVec v v).charpoly :=
    eigenbasisRankOneUpdateCharpoly (hA := hA) (σ := σ) (u := u)
  have hDiag :
      Matrix.diagonal (hA.eigenvalues₀ ∘ e.symm) = Matrix.diagonal hA.eigenvalues := by
    -- This isolates the hidden `Fintype.equivOfCardEq` indexing used by `eigenvalues`.
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.IsHermitian.eigenvalues, e]
    · simp [hij]
  have hReindex :
      Matrix.diagonal hA.eigenvalues + σ • Matrix.vecMulVec v v =
        Matrix.reindex e e (Matrix.diagonal hA.eigenvalues₀ + σ • Matrix.vecMulVec w w) := by
    -- Reindex the ordered model, then rewrite the diagonal entries to the public `eigenvalues`
    -- spelling once.
    symm
    calc
      Matrix.reindex e e (Matrix.diagonal hA.eigenvalues₀ + σ • Matrix.vecMulVec w w) =
          Matrix.diagonal (hA.eigenvalues₀ ∘ e.symm) + σ • Matrix.vecMulVec v v := by
        simpa [w] using
          reindexDiagonalAddSmulVecMulVec (e := e) (d := hA.eigenvalues₀) (v := v) (σ := σ)
      _ = Matrix.diagonal hA.eigenvalues + σ • Matrix.vecMulVec v v := by
        rw [hDiag]
  calc
    (A + σ • Matrix.vecMulVec u u).charpoly =
        (Matrix.diagonal hA.eigenvalues + σ • Matrix.vecMulVec v v).charpoly := hPublic
    _ =
        (Matrix.reindex e e
          (Matrix.diagonal hA.eigenvalues₀ + σ • Matrix.vecMulVec w w)).charpoly := by
      rw [hReindex]
    _ =
        (Matrix.diagonal hA.eigenvalues₀ + σ • Matrix.vecMulVec w w).charpoly := by
      rw [Matrix.charpoly_reindex]

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
variable (hA : A.IsHermitian) (u : Fin n → ℝ) {σ : ℝ}

/-- If `0 < σ`, then each ordered eigenvalue of `A` is bounded above
by the corresponding ordered eigenvalue of `A + σ • Matrix.vecMulVec u u`. -/
theorem eigenvalues₀_le_rankOneUpdate_of_pos
    (hσ : 0 < σ) (i : Fin n) :
    hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) ≤
      (hA.add_smul_vecMulVec_self σ u).eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm i) := by
  refine hA.eigenvalues₀_le_of_sub_posSemidef (hA.add_smul_vecMulVec_self σ u) ?_ _
  rw [add_sub_cancel_left]
  simpa using (Matrix.posSemidef_vecMulVec_self_star u).smul hσ.le

/-- If `σ < 0`, then each ordered eigenvalue of
`A + σ • Matrix.vecMulVec u u` is bounded above by the corresponding ordered eigenvalue of `A`. -/
theorem rankOneUpdate_eigenvalues₀_le_of_neg
    (hσ : σ < 0) (i : Fin n) :
    (hA.add_smul_vecMulVec_self σ u).eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm i) ≤
      hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by
  refine (hA.add_smul_vecMulVec_self σ u).eigenvalues₀_le_of_sub_posSemidef hA ?_ _
  rw [sub_add_eq_sub_sub, sub_self, zero_sub, ← neg_smul]
  simpa using (Matrix.posSemidef_vecMulVec_self_star u).smul (neg_nonneg.mpr hσ.le)

end

section

/-- A last-coordinate rank-one update disappears after taking
the `Fin.castSucc` principal submatrix. -/
private theorem lastCoordinateUpdatePrincipalCastSucc_eq
    {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (τ : ℝ) :
    (B + τ • Matrix.vecMulVec (Pi.single (Fin.last n) 1) (Pi.single (Fin.last n) 1)).submatrix
        Fin.castSucc Fin.castSucc =
      B.submatrix Fin.castSucc Fin.castSucc := by
  -- Restricting to `Fin.castSucc` removes the last coordinate, so the update term vanishes.
  ext i j
  simp [Matrix.submatrix_apply, Matrix.vecMulVec, Fin.castSucc_ne_last]

/-- Replacing the last row by the last basis vector extracts
the `Fin.castSucc` principal minor. -/
private theorem det_updateRow_last_single_eq_det_castSucc_submatrix
    {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (M.updateRow (Fin.last n) (Pi.single (Fin.last n) 1)).det =
      (M.submatrix Fin.castSucc Fin.castSucc).det := by
  -- Expand along the replaced last row; only the last-column cofactor survives.
  rw [Matrix.det_succ_row _ (Fin.last n)]
  rw [Finset.sum_eq_single (Fin.last n)]
  · rw [Matrix.submatrix_updateRow_succAbove]
    simp [Fin.succAbove_last]
  · intro j hj hne
    simp [hne]
  · intro h
    simp at h

/-- The last-coordinate rank-one update changes the
characteristic matrix by a single last-row correction. -/
private theorem charmatrix_lastCoordinateUpdate_eq_updateRow
    {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (τ : ℝ) :
    Matrix.charmatrix
        (B + τ • Matrix.vecMulVec (Pi.single (Fin.last n) 1) (Pi.single (Fin.last n) 1)) =
      (Matrix.charmatrix B).updateRow (Fin.last n)
        ((Matrix.charmatrix B (Fin.last n)) +
          (-Polynomial.C τ) • Pi.single (Fin.last n) 1) := by
  ext i j
  by_cases hi : i = Fin.last n
  · subst hi
    by_cases hj : j = Fin.last n
    · -- The unique changed diagonal entry picks up the `-τ` correction.
      subst hj
      simp [Matrix.vecMulVec, sub_eq_add_neg, add_left_comm, add_comm]
    · -- Off-diagonal entries in the last row are unchanged because the update is diagonal.
      simp [Matrix.charmatrix_apply, Matrix.vecMulVec, hj, sub_eq_add_neg]
  · -- Rows away from the last coordinate are untouched by the update.
    simp [Matrix.updateRow_apply, hi, Matrix.charmatrix_apply, Matrix.vecMulVec, sub_eq_add_neg]

/-- Adding `τ` to the last diagonal entry subtracts `Polynomial.C τ` times the
characteristic polynomial of the `Fin.castSucc` principal submatrix. -/
private theorem charpoly_lastCoordinateUpdate
    {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (τ : ℝ) :
    (B + τ • Matrix.vecMulVec (Pi.single (Fin.last n) 1) (Pi.single (Fin.last n) 1)).charpoly =
      B.charpoly - Polynomial.C τ * (B.submatrix Fin.castSucc Fin.castSucc).charpoly := by
  -- Rewrite the updated characteristic matrix as a single last-row perturbation.
  rw [Matrix.charpoly, Matrix.charpoly, charmatrix_lastCoordinateUpdate_eq_updateRow]
  -- Linearize the determinant in that row, then identify the surviving cofactor.
  rw [Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul]
  rw [det_updateRow_last_single_eq_det_castSucc_submatrix]
  have hPrincipalCharmatrix :
      (Matrix.charmatrix B).submatrix Fin.castSucc Fin.castSucc =
        Matrix.charmatrix (B.submatrix Fin.castSucc Fin.castSucc) := by
    -- Deleting the last row and column commutes with forming the characteristic matrix.
    ext i j
    obtain rfl | hij := eq_or_ne i j
    · simp
    · simp [hij]
  rw [hPrincipalCharmatrix, Matrix.charpoly]
  ring

variable {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
variable (hA : A.IsHermitian) (u : Fin (n + 1) → ℝ) {σ : ℝ}

/-- If `0 < σ`, then every nonterminal ordered eigenvalue of
`A + σ • Matrix.vecMulVec u u` is bounded above by the preceding ordered eigenvalue of `A`. -/
theorem rankOneUpdate_eigenvalues₀_succ_le_of_pos
    (hσ : 0 < σ) (i : Fin n) :
    (hA.add_smul_vecMulVec_self σ u).eigenvalues₀
        (Fin.cast (Fintype.card_fin (n + 1)).symm i.succ) ≤
      hA.eigenvalues₀
        (Fin.cast (Fintype.card_fin (n + 1)).symm (Fin.castSucc i)) := by
  refine (hA.add_smul_vecMulVec_self σ u).eigenvalues₀_le_of_rank_sub_le hA _ _ ?_
  rw [add_sub_cancel_left, Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero hσ.ne')]
  exact (Nat.add_le_add_right (Matrix.rank_vecMulVec_le u u) i.val).trans
    (Nat.add_comm 1 i.val).le

/-- If `σ < 0`, then every nonterminal ordered eigenvalue of `A` is
bounded above by the preceding ordered eigenvalue of `A + σ • Matrix.vecMulVec u u`. -/
theorem eigenvalues₀_succ_le_rankOneUpdate_of_neg
    (hσ : σ < 0) (i : Fin n) :
    hA.eigenvalues₀
        (Fin.cast (Fintype.card_fin (n + 1)).symm i.succ) ≤
      (hA.add_smul_vecMulVec_self σ u).eigenvalues₀
        (Fin.cast (Fintype.card_fin (n + 1)).symm (Fin.castSucc i)) := by
  refine hA.eigenvalues₀_le_of_rank_sub_le (hA.add_smul_vecMulVec_self σ u) _ _ ?_
  rw [sub_add_eq_sub_sub, sub_self, zero_sub, ← neg_smul,
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr hσ.ne))]
  exact (Nat.add_le_add_right (Matrix.rank_vecMulVec_le u u) i.val).trans
    (Nat.add_comm 1 i.val).le

end

end Matrix.IsHermitian

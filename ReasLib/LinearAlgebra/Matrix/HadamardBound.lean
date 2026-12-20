/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import ReasLib.Analysis.InnerProductSpace.EuclideanSpace

/-!
# Hadamard bounds for real matrices

The absolute determinant of a real square matrix is at most the product of
the Euclidean norms of its columns. In particular, an entrywise absolute
bound of `M` gives the determinant bound `n^(n/2) M^n` in dimension `n`.

For an invertible matrix, the norm of a column of the inverse transpose,
multiplied by the absolute determinant, is bounded by the product of the
original column norms with the corresponding column omitted.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer
  Programming*, Sections 9.1 and 9.5.
-/

public section

open scoped BigOperators EuclideanSpace
open Matrix

namespace Matrix


/-- The product of the Euclidean norms of the columns of a square real matrix. -/
@[expose] noncomputable def columnNormProduct {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∏ j : Fin n, ‖WithLp.toLp 2 (B.col j)‖

/-- The column norm product expands into the product of the norms of the columns `B.col j`. -/
theorem columnNormProduct_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    B.columnNormProduct = ∏ j : Fin n, ‖WithLp.toLp 2 (B.col j)‖ :=
  rfl

/-- The determinant of the columns of a matrix in the standard Euclidean basis equals its matrix determinant. -/
theorem basisFun_det_matrix_cols_eq_det {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det (fun j ↦ WithLp.toLp 2 (B.col j)) = B.det := by
  rw [Module.Basis.det_apply]
  congr 1

/-- Hadamard's inequality bounds the absolute determinant of Euclidean vectors by the product of their norms. -/
theorem abs_basisFun_det_le_prod_norm {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    |(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det v| ≤ ∏ i, ‖v i‖ := by
  let o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation
  simpa [o.volumeForm_robust' (EuclideanSpace.basisFun (Fin n) ℝ) v] using
    o.abs_volumeForm_apply_le v

/-- Applying the total inverse transpose to the standard vector at `i` gives row `i` of the
inverse. -/
theorem inv_transpose_mulVec_single_apply
    {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    ((B.transpose)⁻¹ *ᵥ Pi.single i 1) j = B⁻¹ i j := by
  simp only [← Matrix.transpose_nonsing_inv, Matrix.mulVec_single_one, Matrix.col_apply,
    Matrix.transpose_apply]

/-- Hadamard’s inequality bounds the absolute determinant by the product of the Euclidean column
norms. -/
theorem abs_det_le_prod_column_norm
    {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.det| ≤ ∏ j : Fin n, ‖WithLp.toLp 2 (A.col j)‖ := by
  rw [← Matrix.basisFun_det_matrix_cols_eq_det A]
  exact Matrix.abs_basisFun_det_le_prod_norm (fun j ↦ WithLp.toLp 2 (A.col j))

/-- For a nonsingular real matrix, the norm of an inverse-transpose column times the
absolute determinant is bounded by the product of the complementary column norms. -/
theorem inv_transpose_column_norm_mul_abs_det_le_prod_erase
    {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : IsUnit B.det)
    (i : Fin n) :
    ‖(WithLp.toLp 2 ((B.transpose)⁻¹ *ᵥ Pi.single i 1) :
        EuclideanSpace ℝ (Fin n))‖ * |B.det| ≤
      ∏ j ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (B.col j)‖ := by
  classical
  let q : Fin n → ℝ := (B.transpose)⁻¹ *ᵥ Pi.single i 1
  have htranspose : IsUnit B.transpose.det := Matrix.isUnit_det_transpose B hB
  have hrecover : B.transpose *ᵥ q = Pi.single i 1 := by
    -- Multiplying the inverse-transpose column by `Bᵀ` recovers the standard basis vector.
    calc
      B.transpose *ᵥ q =
          (B.transpose * (B.transpose)⁻¹) *ᵥ Pi.single i 1 := by
            rw [← Matrix.mulVec_mulVec]
      _ = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single i 1 := by
            rw [Matrix.mul_nonsing_inv _ htranspose]
      _ = Pi.single i 1 := Matrix.one_mulVec _
  have hq_ne : q ≠ 0 := by
    intro hq
    have hi := congrFun hrecover i
    simp [hq] at hi
  have hq_pos : 0 < ‖(WithLp.toLp 2 q : EuclideanSpace ℝ (Fin n))‖ := by
    exact norm_pos_iff.mpr (by simpa using hq_ne)
  have hq_coord (j : Fin n) : q j = B⁻¹ i j := by
    exact Matrix.inv_transpose_mulVec_single_apply B i j
  have hq_dot : (B⁻¹ *ᵥ q) i = q ⬝ᵥ q := by
    -- The `i`th row of `B⁻¹` is exactly the coordinate vector `q`.
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [hq_coord j]
  have hdet_update : (B.updateCol i q).det = B.det * (q ⬝ᵥ q) := by
    -- Cramer's rule computes the determinant after replacing column `i` by `q`.
    have hcramer := congrFun (B.det_smul_inv_mulVec_eq_cramer q hB) i
    simpa only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, hq_dot] using hcramer.symm
  have habs_det_update :
      |(B.updateCol i q).det| =
        |B.det| * ‖(WithLp.toLp 2 q : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
    calc
      |(B.updateCol i q).det| = |B.det * (q ⬝ᵥ q)| := by rw [hdet_update]
      _ = |B.det| * |‖(WithLp.toLp 2 q : EuclideanSpace ℝ (Fin n))‖ ^ 2| := by
        rw [abs_mul, EuclideanSpace.dotProduct_self_eq_norm_toLp_sq]
      _ = |B.det| * ‖(WithLp.toLp 2 q : EuclideanSpace ℝ (Fin n))‖ ^ 2 :=
        congrArg (fun t : ℝ ↦ |B.det| * t) (abs_of_nonneg (sq_nonneg _))
  have hprod_update :
      (∏ j : Fin n, ‖WithLp.toLp 2 ((B.updateCol i q).col j)‖) =
        ‖(WithLp.toLp 2 q : EuclideanSpace ℝ (Fin n))‖ *
          ∏ j ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (B.col j)‖ := by
    -- Split off the replaced column; every complementary column is unchanged.
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j ↦ ‖WithLp.toLp 2 ((B.updateCol i q).col j)‖) (Finset.mem_univ i)]
    congr 1
    · congr 1
      ext k
      simp [Matrix.col_apply]
    · refine Finset.prod_congr rfl ?_
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      congr 1
      ext k
      simp [Matrix.col_apply, hji]
  have hhadamard := Matrix.abs_det_le_prod_column_norm (B.updateCol i q)
  rw [habs_det_update, hprod_update] at hhadamard
  -- Cancel the positive norm of the dual column from Hadamard's inequality.
  refine le_of_mul_le_mul_left ?_ hq_pos
  calc
    ‖(WithLp.toLp 2 q : EuclideanSpace ℝ (Fin n))‖ *
          (‖(WithLp.toLp 2 q : EuclideanSpace ℝ (Fin n))‖ * |B.det|) =
        |B.det| * ‖(WithLp.toLp 2 q : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by ring
    _ ≤ ‖(WithLp.toLp 2 q : EuclideanSpace ℝ (Fin n))‖ *
          ∏ j ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (B.col j)‖ := hhadamard

/-- An entrywise bound gives an upper bound on each Euclidean column norm. -/
theorem matrix_col_norm_le_sqrt_card_mul {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) {M : ℝ}
    (hM0 : 0 ≤ M) (hM_bound : ∀ i j, |B i j| ≤ M) :
    ∀ j, ‖WithLp.toLp 2 (B.col j)‖ ≤ Real.sqrt n * M := by
  intro j
  have hsq : ‖WithLp.toLp 2 (B.col j)‖ ^ 2 ≤ (Real.sqrt n * M) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ i, (B.col j i) ^ 2 ≤ ∑ i : Fin n, M ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hij : |B i j| ≤ M := hM_bound i j
        have hleft : -M ≤ B i j := (abs_le.mp hij).1
        have hright : B i j ≤ M := (abs_le.mp hij).2
        simp [Matrix.col_apply]
        nlinarith
      _ = n * M ^ 2 := by simp
      _ = (Real.sqrt n * M) ^ 2 := by
        calc
          (n : ℝ) * M ^ 2 = (Real.sqrt n) ^ 2 * M ^ 2 := by
            rw [Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)]
          _ = (Real.sqrt n * M) ^ 2 := by ring
  have hright_nonneg : 0 ≤ Real.sqrt n * M := mul_nonneg (Real.sqrt_nonneg _) hM0
  nlinarith [hsq, norm_nonneg (WithLp.toLp 2 (B.col j)), hright_nonneg]

/-- The product of identical bounds `(√n M)^n` is `n^(n/2) M^n`. -/
theorem sqrt_card_mul_pow_eq_rpow_card_div_two_mul_pow {n : ℕ} (M : ℝ) :
    (Real.sqrt n * M) ^ n = Real.rpow (n : ℝ) ((n : ℝ) / 2) * M ^ n := by
  rw [mul_pow]
  congr 1
  rw [← Real.rpow_natCast, Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul (show 0 ≤ (n : ℝ) by positivity)]
  congr 1
  ring

/-- Hadamard's determinant bound for matrices indexed by `Fin n`. -/
theorem abs_det_le_rpow_card_div_two_mul_pow_fin {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (M : ℝ) (hM_bound : ∀ i j, |B i j| ≤ M) :
    |B.det| ≤ Real.rpow (n : ℝ) ((n : ℝ) / 2) * M ^ n := by
  cases n with
  | zero =>
      simp
  | succ n =>
      have hM0 : 0 ≤ M := by
        have h00 : |B 0 0| ≤ M := hM_bound 0 0
        exact le_trans (abs_nonneg _) h00
      calc
        |B.det| =
            |(EuclideanSpace.basisFun (Fin n.succ) ℝ).toBasis.det
                (fun j ↦ WithLp.toLp 2 (B.col j))| := by
              rw [basisFun_det_matrix_cols_eq_det]
        _ ≤ ∏ j, ‖WithLp.toLp 2 (B.col j)‖ := abs_basisFun_det_le_prod_norm _
        _ ≤ ∏ _j : Fin n.succ, Real.sqrt n.succ * M := by
              apply Finset.prod_le_prod₀
              · intro j hj
                exact norm_nonneg _
              · intro j hj
                exact matrix_col_norm_le_sqrt_card_mul B hM0 hM_bound j
        _ = (Real.sqrt n.succ * M) ^ n.succ := by simp
        _ = Real.rpow (n.succ : ℝ) ((n.succ : ℝ) / 2) * M ^ n.succ := by
              rw [sqrt_card_mul_pow_eq_rpow_card_div_two_mul_pow]

/-- For a finite index type, an entrywise bound implies the Hadamard determinant bound. -/
theorem abs_det_le_rpow_card_div_two_mul_pow
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ)
    (M : ℝ)
    (hM_bound : ∀ i j, |B i j| ≤ M) :
    |B.det| ≤
      Real.rpow (Fintype.card ι : ℝ) ((Fintype.card ι : ℝ) / 2) * M ^ Fintype.card ι := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let B' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ := B.reindex e e
  have hdet : |B.det| = |B'.det| := by
    simpa [B'] using (Matrix.abs_det_reindex e e B).symm
  have hB'_bound : ∀ i j, |B' i j| ≤ M := by
    intro i j
    simpa [B', Matrix.reindex_apply] using hM_bound (e.symm i) (e.symm j)
  calc
    |B.det| = |B'.det| := hdet
    _ ≤ Real.rpow (Fintype.card ι : ℝ) ((Fintype.card ι : ℝ) / 2) * M ^ Fintype.card ι :=
      abs_det_le_rpow_card_div_two_mul_pow_fin B' M hB'_bound


end Matrix

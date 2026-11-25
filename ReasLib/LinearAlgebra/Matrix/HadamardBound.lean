module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

open scoped BigOperators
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
  -- Local instance justification (proof-local temporary data): the volume-form inequality requires this finrank fact.
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨by
    simp⟩
  simpa [o.volumeForm_robust' (EuclideanSpace.basisFun (Fin n) ℝ) v] using
    o.abs_volumeForm_apply_le v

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
              apply Finset.prod_le_prod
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

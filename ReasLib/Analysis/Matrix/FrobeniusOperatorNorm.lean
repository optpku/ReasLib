/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Analysis.Matrix.Frobenius
public import ReasLib.Analysis.Matrix.LpOperatorNorm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Frobenius and Euclidean operator norms

For a real rectangular matrix, the squared Frobenius norm is the sum of the squared
Euclidean column norms. This identity gives a product bound using the Frobenius norm of
either factor and the Euclidean operator norm of the other factor.

The module also bounds the Frobenius norm by the Euclidean operator norm times the square
root of the number of columns. It bounds both norms by the maximum absolute entry times
the square root of the number of entries.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapters 1 and 5.
-/

@[expose] public section

open Matrix
open scoped BigOperators Matrix

open scoped Matrix.Norms.Frobenius

namespace Matrix

/-- The Frobenius norm is the square root of the sum of squared Euclidean column norms. -/
theorem frobenius_norm_eq_sqrt_sum_col_l2_sq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ = Real.sqrt (∑ j : Fin n, (l2Norm (A.col j)) ^ 2) := by
  have hcol :
      ∀ j : Fin n, (l2Norm (A.col j)) ^ 2 = ∑ i : Fin m, |A i j| ^ (2 : ℕ) := by
    intro j
    rw [l2Norm_eq_sqrt_sum_sq]
    -- Square the Euclidean column norm to recover the entrywise sum of squares in that column.
    simpa using Real.sq_sqrt (Finset.sum_nonneg fun i _hi ↦ by
      exact sq_nonneg (A i j))
  -- Reindex the Frobenius entrywise square sum by columns and rewrite each column block.
  calc
    ‖A‖ = Real.sqrt (∑ i : Fin m, ∑ j : Fin n, |A i j| ^ (2 : ℕ)) := frobenius_norm_eq_sqrt_sum_abs_sq A
    _ = Real.sqrt (∑ j : Fin n, ∑ i : Fin m, |A i j| ^ (2 : ℕ)) := by rw [Finset.sum_comm]
    _ = Real.sqrt (∑ j : Fin n, (l2Norm (A.col j)) ^ 2) := by
          congr 1
          exact Finset.sum_congr rfl fun j _hj ↦ (hcol j).symm

/-- The Frobenius norm square is the sum of the squared
Euclidean column norms. -/
theorem frobenius_norm_sq_eq_sum_col_l2_sq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ j : Fin n, (l2Norm (A.col j)) ^ 2 := by
  rw [frobenius_norm_eq_sqrt_sum_col_l2_sq]
  -- The sum of squared Euclidean column norms is nonnegative, so squaring the square root
  -- returns the sum itself.
  exact Real.sq_sqrt (Finset.sum_nonneg fun j _hj ↦ sq_nonneg (l2Norm (A.col j)))

/-- The Frobenius norm of `A * B` is controlled by the
spectral norm of `A` and the Frobenius norm of `B`. -/
theorem frobenius_norm_mul_le_l2_left {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    ‖A * B‖ ≤ lpMatrixNorm (2 : ENNReal) A * ‖B‖ := by
  have hA_nonneg : 0 ≤ lpMatrixNorm (2 : ENNReal) A :=
    inducedMatrixNorm_nonneg (lpNorm (2 : ENNReal)) (lpNorm (2 : ENNReal)) A
  have hTarget_nonneg : 0 ≤ lpMatrixNorm (2 : ENNReal) A * ‖B‖ :=
    mul_nonneg hA_nonneg (norm_nonneg B)
  refine (sq_le_sq₀ (norm_nonneg _) hTarget_nonneg).1 ?_
  calc
    ‖A * B‖ ^ 2 = ∑ j : Fin n, (l2Norm ((A * B).col j)) ^ 2 := by
          exact frobenius_norm_sq_eq_sum_col_l2_sq (A * B)
    _ = ∑ j : Fin n, (l2Norm (A *ᵥ B.col j)) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro j _hj
      rfl
    _ ≤ ∑ j : Fin n, (lpMatrixNorm (2 : ENNReal) A * (l2Norm (B.col j))) ^ 2 := by
          refine Finset.sum_le_sum ?_
          intro j _hj
          exact (sq_le_sq₀
            (l2Norm_isVectorNorm.nonneg _) (mul_nonneg hA_nonneg (l2Norm_isVectorNorm.nonneg _))).2
            (l2OperatorMatrixNorm_mulVec_le A (B.col j))
    _ = ∑ j : Fin n, (lpMatrixNorm (2 : ENNReal) A) ^ 2 * (l2Norm (B.col j)) ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro j _hj
          ring
    _ = (lpMatrixNorm (2 : ENNReal) A) ^ 2 * ∑ j : Fin n, (l2Norm (B.col j)) ^ 2 := by
          rw [Finset.mul_sum]
    _ = (lpMatrixNorm (2 : ENNReal) A) ^ 2 * ‖B‖ ^ 2 := by
          rw [frobenius_norm_sq_eq_sum_col_l2_sq]
    _ = (lpMatrixNorm (2 : ENNReal) A * ‖B‖) ^ 2 := by ring

/-- The Frobenius norm satisfies the mixed spectral/Frobenius
estimate `‖A B‖_F ≤ min {‖A‖₂ ‖B‖_F, ‖A‖_F ‖B‖₂}`. -/
theorem frobenius_norm_mul_le_min_l2 {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    ‖A * B‖ ≤
      min (lpMatrixNorm (2 : ENNReal) A * ‖B‖) (‖A‖ * lpMatrixNorm (2 : ENNReal) B) := by
  have hLeft : ‖A * B‖ ≤ lpMatrixNorm (2 : ENNReal) A * ‖B‖ :=
    frobenius_norm_mul_le_l2_left A B
  have hRight :
      ‖A * B‖ ≤ ‖A‖ * lpMatrixNorm (2 : ENNReal) B := by
    -- Apply the left estimate to transposes and rewrite back using transpose invariance.
    have hBtranspose :
        lpMatrixNorm (2 : ENNReal) Bᵀ = lpMatrixNorm (2 : ENNReal) B := by
      rw [l2MatrixNorm_eq_l2OperatorNorm, l2MatrixNorm_eq_l2OperatorNorm]
      simpa using Matrix.l2_opNorm_conjTranspose B
    calc
      ‖A * B‖ = ‖Bᵀ * Aᵀ‖ := by
            rw [← Matrix.transpose_mul, Matrix.frobenius_norm_transpose]
      _ ≤ lpMatrixNorm (2 : ENNReal) Bᵀ * ‖Aᵀ‖ :=
            frobenius_norm_mul_le_l2_left Bᵀ Aᵀ
      _ = ‖A‖ * lpMatrixNorm (2 : ENNReal) B := by
            rw [hBtranspose, Matrix.frobenius_norm_transpose, mul_comm]
  -- Both mixed bounds hold, so the minimum of the two also bounds `‖A * B‖`.
  exact le_min hLeft hRight

/-- For a real rectangular matrix `E`, the ratio of the Euclidean norm of `E u`
to the product of the Frobenius norm of `E` and the Euclidean norm of `u` belongs to `[0, 1]`. -/
theorem norm_apply_div_frobenius_norm_mul_norm_mem_Icc
    {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    ‖E.toEuclideanLin u‖ / (‖E‖ * ‖u‖) ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hden : ‖E‖ * ‖u‖ = 0
  · -- A zero denominator forces either the matrix or the vector to vanish, hence the ratio is `0`.
    rcases mul_eq_zero.mp hden with hE | hu
    · have hE0 : E = 0 := norm_eq_zero.mp hE
      subst hE0
      simp
    · have hu0 : u = 0 := norm_eq_zero.mp hu
      subst hu0
      simp
  · -- Otherwise divide the Frobenius-norm matrix-vector estimate by the positive denominator.
    have hden_nonneg : 0 ≤ ‖E‖ * ‖u‖ := mul_nonneg (norm_nonneg E) (norm_nonneg u)
    have hden_pos : 0 < ‖E‖ * ‖u‖ := lt_of_le_of_ne hden_nonneg (Ne.symm hden)
    have hbound : ‖E.toEuclideanLin u‖ ≤ ‖E‖ * ‖u‖ := by
      calc
        ‖E.toEuclideanLin u‖ ≤ ‖E.toEuclideanLin.toContinuousLinearMap‖ * ‖u‖ :=
          E.toEuclideanLin.toContinuousLinearMap.le_opNorm u
        _ ≤ ‖E‖ * ‖u‖ :=
          mul_le_mul_of_nonneg_right (toEuclideanLin_opNorm_le_frobenius_norm E) (norm_nonneg u)
    constructor
    · exact div_nonneg (norm_nonneg (E.toEuclideanLin u)) hden_nonneg
    · exact (div_le_one₀ hden_pos).2 hbound

end Matrix

/-- The Euclidean norm of each column is bounded by the maximum absolute entry
times the square root of the number of rows. -/
private lemma Matrix.col_l2Norm_le_sqrt_rows_mul_maxEntryNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    (l2Norm (A.col j)) ≤ Real.sqrt (m : ℝ) * matrixMaxEntryNorm A := by
  have hmaxnonneg : 0 ≤ matrixMaxEntryNorm A := by
    unfold matrixMaxEntryNorm
    rw [Matrix.norm_def]
    exact norm_nonneg _
  calc
    (l2Norm (A.col j)) ≤ Real.sqrt (m : ℝ) * (linftyNorm (A.col j)) := by
      -- First move from the Euclidean column norm to the column sup norm.
      exact vectorTwoNorm_le_sqrt_mul_vectorInfNorm (A.col j)
    _ ≤ Real.sqrt (m : ℝ) * matrixMaxEntryNorm A := by
      -- Then each column entry is bounded by the elementwise matrix supremum norm.
      gcongr
      rw [linftyNorm_eq_iSup_abs]
      refine Real.iSup_le ?_ hmaxnonneg
      intro i
      simpa [matrixMaxEntryNorm, Matrix.col_apply, Real.norm_eq_abs] using
        (Matrix.norm_entry_le_entrywise_sup_norm A (i := i) (j := j))

/-- The Frobenius norm of a real rectangular matrix is bounded by the maximum absolute
entry times the square root of the number of entries. -/
theorem matrixFrobeniusNorm_le_sqrt_mul_matrixMaxEntryNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobeniusNorm A ≤ Real.sqrt ((m * n : ℕ) : ℝ) * matrixMaxEntryNorm A := by
  have hEntry : 0 ≤ matrixMaxEntryNorm A := by
    unfold matrixMaxEntryNorm
    rw [Matrix.norm_def]
    exact norm_nonneg _
  refine (sq_le_sq₀ (norm_nonneg A) (mul_nonneg (Real.sqrt_nonneg _) hEntry)).1 ?_
  change ‖A‖ ^ 2 ≤ _
  rw [Matrix.frobenius_norm_sq_eq_sum_col_l2_sq]
  calc
    ∑ j : Fin n, l2Norm (A.col j) ^ 2 ≤
        ∑ _j : Fin n, (Real.sqrt (m : ℝ) * matrixMaxEntryNorm A) ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact (sq_le_sq₀ (l2Norm_isVectorNorm.nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hEntry)).2
        (Matrix.col_l2Norm_le_sqrt_rows_mul_maxEntryNorm A j)
    _ = (n : ℝ) * (Real.sqrt (m : ℝ) * matrixMaxEntryNorm A) ^ 2 := by simp
    _ = (Real.sqrt ((m * n : ℕ) : ℝ) * matrixMaxEntryNorm A) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Nat.cast_mul]
      ring

/-- The Frobenius norm of a real rectangular matrix is bounded by the Euclidean operator
norm times the square root of the number of columns. -/
theorem matrixFrobeniusNorm_le_sqrt_cols_mul_matrixL2OperatorNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobeniusNorm A ≤ Real.sqrt (n : ℝ) * matrixL2OperatorNorm A := by
  have hOp : 0 ≤ matrixL2OperatorNorm A := by
    unfold matrixL2OperatorNorm
    rw [Matrix.l2_opNorm_def]
    exact norm_nonneg _
  refine (sq_le_sq₀ (norm_nonneg A) (mul_nonneg (Real.sqrt_nonneg _) hOp)).1 ?_
  change ‖A‖ ^ 2 ≤ _
  rw [Matrix.frobenius_norm_sq_eq_sum_col_l2_sq]
  calc
    ∑ j : Fin n, l2Norm (A.col j) ^ 2 ≤ ∑ _j : Fin n, matrixL2OperatorNorm A ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [l2Norm_eq_sqrt_sum_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simpa only [Matrix.col_apply, sq_abs] using Matrix.sum_sq_col_le_l2_opNorm_sq A j
    _ = (n : ℝ) * matrixL2OperatorNorm A ^ 2 := by simp
    _ = (Real.sqrt (n : ℝ) * matrixL2OperatorNorm A) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]

/-- The Euclidean operator norm of a real rectangular matrix is bounded by the maximum
absolute entry times the square root of the number of entries. -/
theorem matrixL2OperatorNorm_le_sqrt_mul_matrixMaxEntryNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixL2OperatorNorm A ≤ Real.sqrt ((m * n : ℕ) : ℝ) * matrixMaxEntryNorm A :=
  (Matrix.toEuclideanLin_opNorm_le_frobenius_norm A).trans
    (matrixFrobeniusNorm_le_sqrt_mul_matrixMaxEntryNorm A)

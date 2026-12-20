/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.Frobenius
public import ReasLib.Analysis.Matrix.LpOperatorNorm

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
  change ‖A‖ = Real.sqrt (∑ j, ‖WithLp.toLp 2 (A.col j)‖ ^ 2)
  rw [← frobenius_norm_sq_eq_sum_norm_col_sq, Real.sqrt_sq (norm_nonneg _)]

/-- The Frobenius norm square is the sum of the squared
Euclidean column norms. -/
theorem frobenius_norm_sq_eq_sum_col_l2_sq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ j : Fin n, (l2Norm (A.col j)) ^ 2 := by
  exact frobenius_norm_sq_eq_sum_norm_col_sq A

/-- The Frobenius norm of `A * B` is controlled by the
spectral norm of `A` and the Frobenius norm of `B`. -/
theorem frobenius_norm_mul_le_l2_left {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    ‖A * B‖ ≤ lpMatrixNorm (2 : ENNReal) A * ‖B‖ := by
  rw [l2MatrixNorm_eq_l2OperatorNorm]
  exact frobenius_norm_mul_le_opNorm_left A B

/-- The Frobenius norm satisfies the mixed spectral/Frobenius
estimate `‖A B‖_F ≤ min {‖A‖₂ ‖B‖_F, ‖A‖_F ‖B‖₂}`. -/
theorem frobenius_norm_mul_le_min_l2 {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    ‖A * B‖ ≤
      min (lpMatrixNorm (2 : ENNReal) A * ‖B‖) (‖A‖ * lpMatrixNorm (2 : ENNReal) B) := by
  refine le_min (frobenius_norm_mul_le_l2_left A B) ?_
  have hT : lpMatrixNorm (2 : ENNReal) Bᵀ = lpMatrixNorm (2 : ENNReal) B := by
    rw [l2MatrixNorm_eq_l2OperatorNorm, l2MatrixNorm_eq_l2OperatorNorm]
    simpa using Matrix.l2_opNorm_conjTranspose B
  simpa only [← transpose_mul, frobenius_norm_transpose, hT, mul_comm] using
    frobenius_norm_mul_le_l2_left Bᵀ Aᵀ

/-- For a real rectangular matrix `E`, the ratio of the Euclidean norm of `E u`
to the product of the Frobenius norm of `E` and the Euclidean norm of `u` belongs to `[0, 1]`. -/
theorem norm_apply_div_frobenius_norm_mul_norm_mem_Icc
    {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    ‖E.toEuclideanLin u‖ / (‖E‖ * ‖u‖) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  rcases (mul_nonneg (norm_nonneg E) (norm_nonneg u)).eq_or_lt with he | h
  · rw [← he, div_zero]
    exact zero_le_one
  exact (div_le_one₀ h).mpr (toEuclideanLin_apply_le_frobenius_norm E u)

end Matrix

private lemma entry_le_maxEntryNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrixMaxEntryNorm A ∧ ∀ i j, ‖A i j‖ ≤ matrixMaxEntryNorm A := by
  have h : 0 ≤ matrixMaxEntryNorm A := by
    unfold matrixMaxEntryNorm
    rw [Matrix.norm_def]
    exact norm_nonneg _
  exact ⟨h, (Matrix.norm_le_iff h).mp le_rfl⟩

/-- The Frobenius norm of a real rectangular matrix is bounded by the maximum absolute
entry times the square root of the number of entries. -/
theorem matrixFrobeniusNorm_le_sqrt_mul_matrixMaxEntryNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobeniusNorm A ≤ Real.sqrt ((m * n : ℕ) : ℝ) * matrixMaxEntryNorm A := by
  obtain ⟨h, he⟩ := entry_le_maxEntryNorm A
  simpa using Matrix.frobenius_norm_le_sqrt_card_mul_of_apply h he

/-- The Frobenius norm of a real rectangular matrix is bounded by the Euclidean operator
norm times the square root of the number of columns. -/
theorem matrixFrobeniusNorm_le_sqrt_cols_mul_matrixL2OperatorNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobeniusNorm A ≤ Real.sqrt (n : ℝ) * matrixL2OperatorNorm A := by
  simpa using! Matrix.frobenius_norm_le_sqrt_card_mul_opNorm A

/-- The Euclidean operator norm of a real rectangular matrix is bounded by the maximum
absolute entry times the square root of the number of entries. -/
theorem matrixL2OperatorNorm_le_sqrt_mul_matrixMaxEntryNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixL2OperatorNorm A ≤ Real.sqrt ((m * n : ℕ) : ℝ) * matrixMaxEntryNorm A :=
  (Matrix.toEuclideanLin_opNorm_le_frobenius_norm A).trans
    (matrixFrobeniusNorm_le_sqrt_mul_matrixMaxEntryNorm A)

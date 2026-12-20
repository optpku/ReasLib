/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.KyFan
public import ReasLib.Analysis.Matrix.SingularValues

/-!
# Ky Fan norms of real matrices

The Ky Fan `k`-norm is the sum of the first `k` singular values in decreasing
order. It agrees with the Ky Fan vector functional evaluated on the singular-value
vector. For `k = 1`, it is the Euclidean operator norm.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 7.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.L2Operator

variable {m n : ℕ}

/-- The Ky Fan `k`-norm of a real matrix is the sum of its first `k` singular
values, equivalently the symmetric spectral function associated to the sum of the `k` largest
absolute coordinates of a vector. -/
noncomputable def ky_fan_matrix_norm (k : ℕ) (X : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Finset.sum (Finset.range k) fun i ↦ X.toEuclideanLin.singularValues i

/-- The defining formula for `ky_fan_matrix_norm` is the sum of the first `k` singular values of
the associated Euclidean linear map. -/
@[simp] theorem ky_fan_matrix_norm_def (k : ℕ) (X : Matrix (Fin m) (Fin n) ℝ) :
    ky_fan_matrix_norm k X =
      Finset.sum (Finset.range k) fun i ↦ X.toEuclideanLin.singularValues i := by
  rfl

/-- The matrix Ky Fan norm is the vector Ky Fan functional applied to the finite singular-value
vector of the matrix. -/
theorem ky_fan_matrix_norm_eq_ky_fan_vector_function_singular_values
    (k : ℕ) (X : Matrix (Fin m) (Fin n) ℝ) :
    ky_fan_matrix_norm k X =
      ky_fan_vector_function k (fun i : Fin (min m n) ↦ X.toEuclideanLin.singularValues i) := by
  -- Rewrite the matrix-side definition to the truncated singular-value sum.
  rw [ky_fan_matrix_norm_def]
  -- On the vector side, singular values are already ordered and nonnegative.
  rw [ky_fan_vector_function_of_antitone_nonneg (v := fun i : Fin (min m n) ↦
    X.toEuclideanLin.singularValues i)]
  · exact sum_range_singular_values_eq_sum_fin_min k X
  · intro i j hij
    exact X.toEuclideanLin.singularValues_antitone (show (i : ℕ) ≤ j from hij)
  · intro i
    exact X.toEuclideanLin.singularValues_nonneg i

/-- The Ky Fan `1`-norm is the largest singular value. -/
@[simp] theorem ky_fan_matrix_norm_one_eq_max_singular_value (X : Matrix (Fin m) (Fin n) ℝ) :
    ky_fan_matrix_norm 1 X = X.toEuclideanLin.singularValues 0 := by
  -- The range sum for `k = 1` contains exactly the index `0`.
  rw [ky_fan_matrix_norm_def]
  simp

/-- The Ky Fan `1`-norm agrees with the Euclidean induced operator norm. -/
theorem ky_fan_matrix_norm_one_eq_l2_induced_matrix_norm (X : Matrix (Fin m) (Fin n) ℝ) :
    ky_fan_matrix_norm 1 X = ‖X‖ := by
  -- First identify the Ky Fan `1`-norm with the top singular value.
  rw [ky_fan_matrix_norm_one_eq_max_singular_value]
  -- Then convert the first singular value to the Euclidean induced matrix norm.
  exact (Matrix.l2_induced_matrix_norm_eq_max_singular_value X).symm

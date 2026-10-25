/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import ReasLib.Analysis.Matrix.SingularValues
public import ReasLib.Analysis.Normed.Lp.PiLp

@[expose] public section

open Matrix WithLp
open scoped BigOperators Matrix

noncomputable section

variable {m n : ℕ}

/-- The Schatten `p`-norm of a real `m × n` matrix is the `ℓ^p` norm of its
finite singular-value vector. -/
noncomputable def matrix_schatten_norm (p : ENNReal) [Fact (1 ≤ p)]
    (X : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖toLp p (fun i : Fin (min m n) ↦ X.toEuclideanLin.singularValues i)‖

notation "S_[" p "]" => matrix_schatten_norm p

/-- The defining formula for the matrix Schatten `p`-norm is the `WithLp p` norm of the singular
value vector. -/
@[simp] theorem matrix_schatten_norm_def (p : ENNReal) [Fact (1 ≤ p)]
    (X : Matrix (Fin m) (Fin n) ℝ) :
    matrix_schatten_norm p X =
      ‖toLp p (fun i : Fin (min m n) ↦ X.toEuclideanLin.singularValues i)‖ := by
  rfl

/-- The matrix Schatten `p`-norm is nonnegative. -/
theorem matrix_schatten_norm_nonneg (p : ENNReal) [Fact (1 ≤ p)]
    (X : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrix_schatten_norm p X := by
  rw [matrix_schatten_norm_def]
  exact norm_nonneg _

/-- The Schatten `1`-norm of a real matrix is the sum of its finite singular values. -/
theorem matrix_schatten_one_norm_eq_sum_singular_values
    (X : Matrix (Fin m) (Fin n) ℝ) :
    S_[(1 : ENNReal)] X =
      ∑ i : Fin (min m n), X.toEuclideanLin.singularValues i := by
  rw [matrix_schatten_norm_def, PiLp.norm_eq_of_L1]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Real.norm_eq_abs, abs_of_nonneg]
  exact X.toEuclideanLin.singularValues_nonneg i

/-- The Schatten `∞`-norm of a real matrix is its largest singular value. -/
theorem matrix_schatten_top_norm_eq_first_singular_value
    (X : Matrix (Fin m) (Fin n) ℝ) :
    S_[⊤] X = X.toEuclideanLin.singularValues 0 := by
  by_cases hk : 0 < min m n
  · -- In the nonempty case, the ordered singular-value vector is antitone and nonnegative, so its
    rw [matrix_schatten_norm_def]
    simpa using linfty_norm_eq_first_of_antitone_nonneg hk
      (fun i j hij ↦
        X.toEuclideanLin.singularValues_antitone (show (i : ℕ) ≤ j from hij))
      (fun i ↦ X.toEuclideanLin.singularValues_nonneg i)
  · -- If `min m n = 0`, then one side of the matrix is empty, so the matrix and all its singular
    have hmin : min m n = 0 := Nat.eq_zero_of_not_pos hk
    have hm_or_hn : m = 0 ∨ n = 0 := by
      omega
    rcases hm_or_hn with hm | hn
    · subst hm
      have hX : X = 0 := Subsingleton.elim _ _
      have hfun : (fun i : Fin (min 0 n) ↦ X.toEuclideanLin.singularValues i) = 0 := by
        ext i
        exact Fin.elim0 i
      have htoLp :
          toLp (⊤ : ENNReal) (fun i : Fin (min 0 n) ↦ X.toEuclideanLin.singularValues i) = 0 := by
        rw [WithLp.toLp_eq_zero]
        exact hfun
      have hσ : X.toEuclideanLin.singularValues 0 = 0 := by
        simp [hX]
      rw [matrix_schatten_norm_def, htoLp, hσ]
      simp
    · subst hn
      have hX : X = 0 := Subsingleton.elim _ _
      have hfun : (fun i : Fin (min m 0) ↦ X.toEuclideanLin.singularValues i) = 0 := by
        rw [Nat.min_eq_right (Nat.zero_le m)]
        ext i
        exact Fin.elim0 i
      have htoLp :
          toLp (⊤ : ENNReal) (fun i : Fin (min m 0) ↦ X.toEuclideanLin.singularValues i) = 0 := by
        rw [WithLp.toLp_eq_zero]
        exact hfun
      have hσ : X.toEuclideanLin.singularValues 0 = 0 := by
        simp [hX]
      rw [matrix_schatten_norm_def, htoLp, hσ]
      simp

section L2Operator

open scoped Matrix.Norms.L2Operator

/-- The Schatten `∞`-norm of a real matrix equals the Euclidean induced matrix operator norm. -/
theorem matrix_schatten_top_norm_eq_l2_induced_matrix_norm
    (X : Matrix (Fin m) (Fin n) ℝ) :
    S_[⊤] X = ‖X‖ := by
  calc
    S_[⊤] X = X.toEuclideanLin.singularValues 0 := by
      exact matrix_schatten_top_norm_eq_first_singular_value X
    _ = ‖X‖ := by
      exact (Matrix.l2_induced_matrix_norm_eq_max_singular_value X).symm

end L2Operator

/-- The Schatten `2`-norm of a real matrix is the Euclidean norm of its singular-value vector. -/
theorem matrix_schatten_two_norm_eq_sqrt_sum_sq_singular_values
    (X : Matrix (Fin m) (Fin n) ℝ) :
    S_[(2 : ENNReal)] X =
      Real.sqrt (∑ i : Fin (min m n), X.toEuclideanLin.singularValues i ^ (2 : ℕ)) := by
  simp [matrix_schatten_norm_def, PiLp.norm_eq_of_L2]

/-- The Schatten `2`-norm of a real matrix equals `√(Tr(Xᵀ X))`. -/
theorem matrix_schatten_two_norm_eq_sqrt_trace_transpose_mul
    (X : Matrix (Fin m) (Fin n) ℝ) :
    S_[(2 : ENNReal)] X =
      Real.sqrt (Matrix.trace (Xᵀ * X)) := by
  rw [matrix_schatten_two_norm_eq_sqrt_sum_sq_singular_values]
  rw [sum_sq_singular_values_eq_trace_transpose_mul]

end

end

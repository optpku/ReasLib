/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
-/

module

public import ReasLib.Analysis.Matrix.Positive

/-!
# Euclidean operator norm via the Gram matrix

The Euclidean operator norm of a real rectangular matrix `A` is the square
root of the supremum of the real spectrum of `Aᵀ * A`. This supremum is
the largest Gram eigenvalue when the column space has positive dimension.
Both sides vanish for matrices with zero columns.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 6.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder

/-- For a real matrix `A`, the operator norm induced by the Euclidean norms on
`ℝ^n` and `ℝ^m` is the square root of the supremum of the real spectrum of the
Gram matrix `Aᵀ * A`. For a nonempty column index this supremum is the largest
eigenvalue. For zero columns both sides are zero. -/
theorem l2OperatorNorm_eq_sqrt_sSup_spectrum_transpose_mul_self
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ = Real.sqrt (sSup (spectrum ℝ (Aᵀ * A))) := by
  cases n with
  | zero =>
      have hA : A = 0 := Subsingleton.elim _ _
      subst A
      simp
  | succ n =>
      have hGram : 0 ≤ Aᵀ * A := by
        rw [Matrix.nonneg_iff_posSemidef]
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_conjTranspose_mul_self A
      have hGreatest := Matrix.isGreatest_spectrum_l2_opNorm_of_nonneg (Aᵀ * A) hGram
      have hGramNorm : ‖Aᵀ * A‖ = ‖A‖ ^ 2 := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, pow_two] using
          Matrix.l2_opNorm_conjTranspose_mul_self A
      rw [hGreatest.csSup_eq, hGramNorm, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg A)]

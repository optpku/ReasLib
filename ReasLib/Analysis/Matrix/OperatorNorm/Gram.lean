module

public import ReasLib.Analysis.Matrix.Positive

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

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.LSmooth.Hessian
public import ReasLib.Analysis.Calculus.Hessian.Matrix
public import ReasLib.Analysis.Matrix.Positive

/-!
# Smoothness and the largest Hessian eigenvalue

For a convex twice continuously differentiable function on a
positive-dimensional real Euclidean space, the gradient is globally
`L`-Lipschitz exactly when the largest eigenvalue of the Hessian matrix is
at most `L` at every point. Convexity makes the Hessian positive
semidefinite, so its Euclidean operator norm equals its largest eigenvalue.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator MatrixOrder

variable {n : ℕ}

/-- A twice continuously differentiable convex function on real Euclidean space of positive
dimension is globally `L`-smooth in the Euclidean norm if and only if the largest decreasing
eigenvalue of its Hessian matrix is at most `L` at every point. -/
theorem convex_is_l_smooth_iff_hessian_max_eigenvalue_le
    {f : (EuclideanSpace ℝ (Fin n)) → ℝ} {L : NNReal} (hn : 0 < n) (hconvex : ConvexOn ℝ Set.univ f)
    (hf : ContDiff ℝ 2 f) :
    is_l_smooth_on f Set.univ L ↔
      ∀ x : (EuclideanSpace ℝ (Fin n)), (hessian_matrix_isHermitian f hf x).eigenvalues₀ ⟨0, by simpa using hn⟩ ≤
        (L : ℝ) := by
  rw [is_l_smooth_iff_hessian_operator_nnnorm_le hf]
  constructor
  · intro hs x
    have hpsd : (hessian_matrix f x).PosSemidef := hessianMatrix_posSemidef hconvex hf x
    -- Translate the Hessian operator bound to the matrix spectrum bound.
    have hmatrixNorm : ‖hessian_matrix f x‖₊ ≤ L := by
      simpa [hessianOperatorNNNorm_eq_hessianMatrixNNNorm hf x] using hs x
    exact
      (Matrix.nnnorm_le_iff_topEigenvalue_le_of_posSemidef (hn := hn)
        (hAherm := hessian_matrix_isHermitian f hf x) (hApos := hpsd)).1 hmatrixNorm
  · intro hs x
    have hpsd : (hessian_matrix f x).PosSemidef := hessianMatrix_posSemidef hconvex hf x
    -- Convert the top-eigenvalue bound back to the Hessian operator norm bound.
    have hmatrixNorm : ‖hessian_matrix f x‖₊ ≤ L := by
      exact
        (Matrix.nnnorm_le_iff_topEigenvalue_le_of_posSemidef (hn := hn)
          (hAherm := hessian_matrix_isHermitian f hf x) (hApos := hpsd)).2 (hs x)
    simpa [hessianOperatorNNNorm_eq_hessianMatrixNNNorm hf x] using hmatrixNorm

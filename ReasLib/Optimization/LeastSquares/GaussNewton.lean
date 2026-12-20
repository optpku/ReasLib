/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Order.LocalExtr
public import ReasLib.Analysis.Convergence.QRate
public import ReasLib.Analysis.Matrix.OperatorNorm
public import ReasLib.Optimization.LeastSquares.NormalEquation
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Calculus.FDeriv.Estimates
import ReasLib.Analysis.Calculus.LeastSquares.Derivatives
import ReasLib.Analysis.Matrix.EuclideanAction
import ReasLib.Analysis.Matrix.FrobeniusOperatorNorm
import ReasLib.Analysis.Matrix.InverseBounds
import ReasLib.Analysis.Matrix.SpectrumExtrema

/-!
# Local convergence of Gauss–Newton

The Gauss–Newton update for minimizing half the squared residual norm solves
the normal equation using the Jacobian Gram matrix. The module bounds the
one-step error by a linear term from the residual-dependent part of the Hessian
plus a quadratic remainder. It also proves local Q-linear convergence under
a spectral gap and local Q-quadratic convergence at a zero of the residual
with positive definite normal matrix.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 7.
-/

public section

noncomputable section

open Filter Matrix
open scoped LeastSquares Matrix.Norms.L2Operator

variable {m n : ℕ}

/-- A local minimizer of the least-squares objective is a
stationary point for the Gauss-Newton gradient `g[r](x)`. -/
private theorem gaussNewtonGradient_eq_zero_of_localMin
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n))
    (hResidualC2 : ContDiff ℝ 2 r)
    (hLocalMin : IsLocalMin (nonlinearLeastSquaresObjective r) xStar) :
    g[r](xStar) = 0 := by
  have hr : DifferentiableAt ℝ r xStar :=
    hResidualC2.contDiffAt.differentiableAt (by norm_num)
  rw [← gradient_nonlinearLeastSquaresObjective r xStar hr, gradient,
    hLocalMin.fderiv_eq_zero, map_zero]

/-- Applying the inverse matrix action to the original
matrix action returns the starting vector. -/
private theorem toEuclideanLin_inv_toEuclideanCLM_apply
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsUnit A)
    (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (A⁻¹)
      (((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A) v) = v := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  change Matrix.toEuclideanLin (A⁻¹)
    (((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A : _ →ₗ[ℝ] _) v) = v
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_mul_apply,
    Matrix.nonsing_inv_mul _ hdet]
  apply WithLp.ofLp_injective
  change (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v.ofLp = v.ofLp
  exact Matrix.one_mulVec _

/-- Inverting one Gauss-Newton normal equation rewrites the
next error as the inverse normal matrix applied to `A(y) (y - xStar) - g(y)`. -/
private theorem gaussNewtonUpdateError_eq_inverseStepResidual
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar y yNext : EuclideanSpace ℝ (Fin n))
    (hAy : IsUnit (gaussNewtonNormalMatrix r y))
    (hStep : solvesGaussNewtonNormalEquation r y yNext) :
    yNext - xStar =
      Matrix.toEuclideanLin ((gaussNewtonNormalMatrix r y)⁻¹)
        (Matrix.toEuclideanLin (gaussNewtonNormalMatrix r y) (y - xStar) - g[r](y)) := by
  let A : Matrix (Fin n) (Fin n) ℝ := gaussNewtonNormalMatrix r y
  have hStep' : Matrix.toEuclideanLin A (yNext - y) = -g[r](y) := by
    simpa [A, solvesGaussNewtonNormalEquation_iff] using hStep
  have hStepInv :
      yNext - y = Matrix.toEuclideanLin (A⁻¹) (-g[r](y)) := by
    -- Rewrite the normal equation after applying the inverse normal matrix.
    calc
      yNext - y
          = Matrix.toEuclideanLin (A⁻¹)
              (((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A)
                (yNext - y)) := by
              simpa [A] using
                (toEuclideanLin_inv_toEuclideanCLM_apply (A := A) hAy (yNext - y)).symm
      _ = Matrix.toEuclideanLin (A⁻¹) (-g[r](y)) := by
            change Matrix.toEuclideanLin (A⁻¹)
              (Matrix.toEuclideanLin A (yNext - y)) = _
            rw [hStep']
  -- Package the inverse-step formula once so the main proof can later inject the Taylor expansion
  -- of `g[r]` without reopening the inverse-cancellation algebra.
  calc
    yNext - xStar = (yNext - y) + (y - xStar) := by abel_nf
    _ = Matrix.toEuclideanLin (A⁻¹) (-g[r](y)) + (y - xStar) := by rw [hStepInv]
    _ = Matrix.toEuclideanLin (A⁻¹)
          (((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A) (y - xStar)) +
        Matrix.toEuclideanLin (A⁻¹) (-g[r](y)) := by
          rw [toEuclideanLin_inv_toEuclideanCLM_apply (A := A) hAy (y - xStar)]
          ac_rfl
    _ = Matrix.toEuclideanLin (A⁻¹)
          (((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A) (y - xStar) - g[r](y)) := by
          simpa [sub_eq_add_neg] using
            ((Matrix.toEuclideanLin (A⁻¹)).map_add
              (((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A) (y - xStar))
              (-g[r](y))).symm

/-- The perturbation term `A(y)⁻¹ G(y) - A(xStar)⁻¹ G(xStar)`
is bounded linearly by the separate Lipschitz bounds for `G` and `A⁻¹`. -/
private theorem inverseNormalMatrixMulHessian_diff_le
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar y : EuclideanSpace ℝ (Fin n)) (M LG LI : ℝ)
    (_hM_nonneg : 0 ≤ M)
    (hLG_nonneg : 0 ≤ LG)
    (_hLI_nonneg : 0 ≤ LI)
    (hInvNorm : ‖(gaussNewtonNormalMatrix r y)⁻¹‖ ≤ M)
    (hHessianDiff : ‖G[r](y) - G[r](xStar)‖ ≤ LG * ‖y - xStar‖)
    (hInverseDiff :
      ‖(gaussNewtonNormalMatrix r y)⁻¹ - (gaussNewtonNormalMatrix r xStar)⁻¹‖ ≤
        LI * ‖y - xStar‖) :
    ‖(gaussNewtonNormalMatrix r y)⁻¹ * G[r](y) -
        (gaussNewtonNormalMatrix r xStar)⁻¹ * G[r](xStar)‖ ≤
      (M * LG + LI * ‖G[r](xStar)‖) * ‖y - xStar‖ := by
  let AyInv : Matrix (Fin n) (Fin n) ℝ := (gaussNewtonNormalMatrix r y)⁻¹
  let AStarInv : Matrix (Fin n) (Fin n) ℝ := (gaussNewtonNormalMatrix r xStar)⁻¹
  let Gy : Matrix (Fin n) (Fin n) ℝ := G[r](y)
  let GStar : Matrix (Fin n) (Fin n) ℝ := G[r](xStar)
  have hdist_nonneg : 0 ≤ ‖y - xStar‖ := norm_nonneg _
  calc
    ‖AyInv * Gy - AStarInv * GStar‖
        = ‖AyInv * (Gy - GStar) + (AyInv - AStarInv) * GStar‖ := by
            rw [show AyInv * Gy - AStarInv * GStar =
                AyInv * (Gy - GStar) + (AyInv - AStarInv) * GStar by
                  rw [mul_sub, sub_mul]
                  abel_nf]
    _ ≤ ‖AyInv * (Gy - GStar)‖ + ‖(AyInv - AStarInv) * GStar‖ := norm_add_le _ _
    _ ≤ ‖AyInv‖ * ‖Gy - GStar‖ + ‖AyInv - AStarInv‖ * ‖GStar‖ := by
          gcongr <;> exact norm_mul_le _ _
    _ ≤ ‖AyInv‖ * (LG * ‖y - xStar‖) + (LI * ‖y - xStar‖) * ‖GStar‖ := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left hHessianDiff (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hInverseDiff (norm_nonneg _))
    _ ≤ M * (LG * ‖y - xStar‖) + (LI * ‖y - xStar‖) * ‖GStar‖ := by
          gcongr
    _ = (M * LG + LI * ‖G[r](xStar)‖) * ‖y - xStar‖ := by
          ring

/-- Inverting the normal matrix turns the correction
matrix into `A(y)⁻¹ G(y) - I`, which is the stable form used in the perturbation estimate. -/
private theorem inverseNormalMatrix_mul_correction_eq_mul_hessian_sub_one
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n))
    (hAy : IsUnit (gaussNewtonNormalMatrix r y)) :
    (gaussNewtonNormalMatrix r y)⁻¹ * S[r](y) =
      (gaussNewtonNormalMatrix r y)⁻¹ * G[r](y) - 1 := by
  let Ay : Matrix (Fin n) (Fin n) ℝ := gaussNewtonNormalMatrix r y
  have hdet : IsUnit Ay.det := (Matrix.isUnit_iff_isUnit_det Ay).mp hAy
  have hHessianSplit : G[r](y) = Ay + S[r](y) := by
    simp [Ay, gaussNewtonNormalMatrix_eq, leastSquaresHessianMatrix]
  -- Rewrite `G(y) = A(y) + S(y)` before cancelling the inverse-normal term.
  calc
    Ay⁻¹ * S[r](y) = Ay⁻¹ * G[r](y) - 1 := by
      symm
      calc
        Ay⁻¹ * G[r](y) - 1 = Ay⁻¹ * (Ay + S[r](y)) - 1 := by rw [hHessianSplit]
        _ = Ay⁻¹ * Ay + Ay⁻¹ * S[r](y) - 1 := by rw [mul_add]
        _ = Ay⁻¹ * S[r](y) := by simp [Matrix.nonsing_inv_mul _ hdet]

/-- The correction-field perturbation is the same as the
`A(y)⁻¹ G(y)` perturbation once the identity terms cancel. -/
private theorem invNormalMulCorrection_sub_eq_hessian_sub
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar y : EuclideanSpace ℝ (Fin n))
    (hAy : IsUnit (gaussNewtonNormalMatrix r y))
    (hAStar : IsUnit (gaussNewtonNormalMatrix r xStar)) :
    (gaussNewtonNormalMatrix r y)⁻¹ * S[r](y) -
        (gaussNewtonNormalMatrix r xStar)⁻¹ * S[r](xStar) =
      (gaussNewtonNormalMatrix r y)⁻¹ * G[r](y) -
        (gaussNewtonNormalMatrix r xStar)⁻¹ * G[r](xStar) := by
  -- Rewrite both correction terms through `A⁻¹ G - I` and cancel the common identity.
  rw [inverseNormalMatrix_mul_correction_eq_mul_hessian_sub_one (r := r) (y := y) hAy,
    inverseNormalMatrix_mul_correction_eq_mul_hessian_sub_one (r := r) (y := xStar) hAStar]
  abel_nf

/-- A Lipschitz least-squares Hessian gives a quadratic bound on the Gauss–Newton step
residual `A(y)(y - xStar) - g(y) + S(y)(y - xStar)` near a stationary point. -/
private theorem gaussNewtonStepResidual_quadraticBound_onBall
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n))
    (hResidualC2 : ContDiff ℝ 2 r)
    (hGradientZero : g[r](xStar) = 0)
    (hHessianLipschitz :
      ∃ δ > 0, ∃ L > 0, ∀ x y : EuclideanSpace ℝ (Fin n),
        x ∈ Metric.ball xStar δ →
        y ∈ Metric.ball xStar δ →
          ‖G[r](x) - G[r](y)‖ ≤ L * ‖x - y‖) :
    ∃ δ > 0, ∃ C > 0, ∀ y : EuclideanSpace ℝ (Fin n),
      y ∈ Metric.ball xStar δ →
        ‖Matrix.toEuclideanLin (gaussNewtonNormalMatrix r y) (y - xStar) - g[r](y) +
            Matrix.toEuclideanLin (S[r](y)) (y - xStar)‖ ≤
          C * ‖y - xStar‖ ^ (2 : ℕ) := by
  rcases hHessianLipschitz with ⟨δ, hδ, L, hL_pos, hLipMatrix⟩
  refine ⟨δ, hδ, (Real.toNNReal L : ℝ) / 2, by positivity, ?_⟩
  intro y hy
  have hxStarBall : xStar ∈ Metric.ball xStar δ := by
    simpa [Metric.mem_ball] using hδ
  have hDiff :
      DifferentiableOn ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ g[r](z)) (Metric.ball xStar δ) := by
    -- The derivative bridge for `g[r]` gives differentiability at every point of the ball.
    intro z hz
    have hzDiff : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin n) ↦ g[r](w)) z :=
      (hasFDerivAt_leastSquaresGradient r z hResidualC2.contDiffAt).differentiableAt
    exact hzDiff.differentiableWithinAt
  have hLip :
      LipschitzOnWith (Real.toNNReal L)
        (fun z : EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) ↦ g[r](w)) z)
        (Metric.ball xStar δ) := by
    -- Rewrite each `fderiv` through `G[r]` and transport the matrix Lipschitz bound by
    -- `Matrix.toEuclideanCLM`.
    exact
      LipschitzOnWith.of_dist_le'
        (s := Metric.ball xStar δ)
        (f := fun z : EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) ↦ g[r](w)) z)
        (K := L)
        (fun u hu v hv ↦ by
          calc
            dist (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) ↦ g[r](w)) u) (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) ↦ g[r](w)) v)
                = ‖fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) ↦ g[r](w)) u - fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) ↦ g[r](w)) v‖ := by
                    simp [dist_eq_norm]
            _ = ‖((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (G[r](u))) -
                  ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (G[r](v)))‖ := by
                  rw [(hasFDerivAt_leastSquaresGradient r u hResidualC2.contDiffAt).fderiv,
                    (hasFDerivAt_leastSquaresGradient r v hResidualC2.contDiffAt).fderiv]
            _ = ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (G[r](u) - G[r](v))‖ := by
                  simp [map_sub]
            _ = ‖G[r](u) - G[r](v)‖ := by
                  simpa using Matrix.l2_opNorm_toEuclideanCLM (G[r](u) - G[r](v))
            _ ≤ L * dist u v := by
                  simpa [dist_eq_norm] using hLipMatrix u v hu hv)
  have hyEq : y + (xStar - y) = xStar := by
    abel_nf
  have hxd : y + (xStar - y) ∈ Metric.ball xStar δ := by
    simpa [hyEq] using hxStarBall
  have hTaylor :=
    norm_sub_sub_fderiv_add_le_of_lipschitzOnWith
      (Metric.ball xStar δ)
      (fun z : EuclideanSpace ℝ (Fin n) ↦ g[r](z))
      y
      (xStar - y)
      (Real.toNNReal L)
      Metric.isOpen_ball
      (convex_ball xStar δ)
      hy
      hDiff
      hLip
      hxd
  have hRemainder :
      ‖Matrix.toEuclideanLin (G[r](y)) (y - xStar) - g[r](y)‖ ≤
        ((Real.toNNReal L : ℝ) / 2) * ‖y - xStar‖ ^ (2 : ℕ) := by
    have hTaylor' :
        ‖g[r](xStar) - g[r](y) -
            ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
              (G[r](y))) (xStar - y)‖ ≤
          ((Real.toNNReal L : ℝ) / 2) * ‖xStar - y‖ ^ (2 : ℕ) := by
      simpa [hyEq, (hasFDerivAt_leastSquaresGradient r y hResidualC2.contDiffAt).fderiv]
        using hTaylor
    have hnorm_rev : ‖xStar - y‖ = ‖y - xStar‖ := by
      rw [norm_sub_rev]
    have hLinear :
        ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
          (G[r](y))) (xStar - y) =
          -Matrix.toEuclideanLin (G[r](y)) (y - xStar) := by
      rw [show xStar - y = -(y - xStar) by abel_nf, map_neg]
      rfl
    calc
      ‖Matrix.toEuclideanLin (G[r](y)) (y - xStar) - g[r](y)‖
          = ‖g[r](xStar) - g[r](y) -
              ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
                (G[r](y))) (xStar - y)‖ := by
              rw [hGradientZero, hLinear]
              abel_nf
      _ ≤ ((Real.toNNReal L : ℝ) / 2) * ‖xStar - y‖ ^ (2 : ℕ) := hTaylor'
      _ = ((Real.toNNReal L : ℝ) / 2) * ‖y - xStar‖ ^ (2 : ℕ) := by
            rw [hnorm_rev]
  have hSplit :
      Matrix.toEuclideanLin (gaussNewtonNormalMatrix r y) (y - xStar) - g[r](y) +
          Matrix.toEuclideanLin (S[r](y)) (y - xStar) =
        Matrix.toEuclideanLin (G[r](y)) (y - xStar) - g[r](y) := by
    -- Split `G(y) = A(y) + S(y)` once and regroup the three terms.
    rw [show G[r](y) = gaussNewtonNormalMatrix r y + S[r](y) by
          simp [leastSquaresHessianMatrix, gaussNewtonNormalMatrix_eq]]
    rw [map_add, LinearMap.add_apply]
    abel_nf
  rw [hSplit]
  exact hRemainder

-- The Euclidean matrix-action reductions and the norm calculations share one elaboration budget.
set_option maxHeartbeats 400000 in
/-- Let `f(x) = nonlinearLeastSquaresObjective r x = (1 / 2) * ‖r x‖^2`,
assume `r ∈ C²`, `xStar` is a local minimizer of the nonlinear least-squares
problem, the iterates `x k` solve the Gauss–Newton normal equation at each step and converge
to `xStar`, and the normal matrix `J(x)ᵀ * J(x)` is positive definite at `xStar` and on a
ball about it. Assume both
`G(x) = leastSquaresHessianMatrix r x` and
`(J(x)ᵀ * J(x))⁻¹ = (gaussNewtonNormalMatrix r x)⁻¹` are Lipschitz in a neighborhood of `xStar`.
Then the one-step error satisfies the bound, with the matrix norms in the linear
coefficient interpreted as Euclidean (`ℓ₂`) operator norms,
`‖x_(k+1) - xStar‖ ≤ ‖(J(xStar)ᵀ * J(xStar))⁻¹‖ * ‖S(xStar)‖ * ‖x_k - xStar‖ +
O(‖x_k - xStar‖^2)` in the standard eventual-inequality form. -/
theorem gaussNewton_errorNorm_eventually_le_linear_plus_quadratic
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xStar : EuclideanSpace ℝ (Fin n))
    (hResidualC2 : ContDiff ℝ 2 r)
    (hLocalMin : IsLocalMin (nonlinearLeastSquaresObjective r) xStar)
    (hStep : ∀ k : ℕ, solvesGaussNewtonNormalEquation r (x k) (x (k + 1)))
    (hGramPosDef : (gaussNewtonNormalMatrix r xStar).PosDef)
    (hTendsto : Tendsto x atTop (nhds xStar))
    (hNormalMatrixPosDef :
      ∃ δ > 0, ∀ y : EuclideanSpace ℝ (Fin n),
        y ∈ Metric.ball xStar δ →
          (gaussNewtonNormalMatrix r y).PosDef)
    (hHessianLipschitz :
      ∃ δ > 0, ∃ L > 0, ∀ x y : EuclideanSpace ℝ (Fin n),
        x ∈ Metric.ball xStar δ →
        y ∈ Metric.ball xStar δ →
          ‖G[r](x) - G[r](y)‖ ≤ L * ‖x - y‖)
    (hInverseLipschitz :
      ∃ δ > 0, ∃ L > 0, ∀ x y : EuclideanSpace ℝ (Fin n),
        x ∈ Metric.ball xStar δ →
        y ∈ Metric.ball xStar δ →
          ‖(gaussNewtonNormalMatrix r x)⁻¹ - (gaussNewtonNormalMatrix r y)⁻¹‖ ≤
            L * ‖x - y‖) :
    ∃ C > 0, ∀ᶠ k : ℕ in atTop,
      ‖x (k + 1) - xStar‖ ≤
        gaussNewtonLinearErrorCoefficient r xStar * ‖x k - xStar‖ +
          C * ‖x k - xStar‖ ^ (2 : ℕ) := by
  let A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := gaussNewtonNormalMatrix r
  -- Start from the stationary-point identity supplied by the local minimizer hypothesis.
  have hGradientZero : g[r](xStar) = 0 :=
    gaussNewtonGradient_eq_zero_of_localMin r xStar hResidualC2 hLocalMin
  rcases hNormalMatrixPosDef with ⟨δPos, hδPos, hPosDefNear⟩
  rcases hHessianLipschitz with ⟨δG, hδG, LG, hLG_pos, hGdiff⟩
  rcases hInverseLipschitz with ⟨δInv, hδInv, LI, hLI_pos, hInvDiff⟩
  rcases gaussNewtonStepResidual_quadraticBound_onBall r xStar hResidualC2 hGradientZero
      ⟨δG, hδG, LG, hLG_pos, hGdiff⟩ with
    ⟨δTaylor, hδTaylor, CTaylor, hCTaylor_pos, hTaylor⟩
  let ε : ℝ := min δPos (min δG (min δInv δTaylor))
  have hε_pos : 0 < ε := by
    dsimp [ε]
    refine lt_min hδPos ?_
    refine lt_min hδG ?_
    exact lt_min hδInv hδTaylor
  have hxStarG : xStar ∈ Metric.ball xStar δG := by
    simpa [Metric.mem_ball] using hδG
  have hxStarInv : xStar ∈ Metric.ball xStar δInv := by
    simpa [Metric.mem_ball] using hδInv
  have hAStarUnit : IsUnit (A xStar) := hGramPosDef.isUnit
  let M : ℝ := ‖(A xStar)⁻¹‖ + LI * ε
  let quadraticCoeff : ℝ := M * CTaylor + (M * LG + LI * ‖G[r](xStar)‖)
  have hM_pos : 0 < M := by
    dsimp [M]
    nlinarith [norm_nonneg ((A xStar)⁻¹), hLI_pos, hε_pos]
  have hQuadraticCoeff_pos : 0 < quadraticCoeff := by
    have hTailNonneg : 0 ≤ M * LG + LI * ‖G[r](xStar)‖ := by
      positivity
    dsimp [quadraticCoeff]
    have hLeadPos : 0 < M * CTaylor := by positivity
    linarith
  have hTail :
      ∀ᶠ k : ℕ in atTop, x k ∈ Metric.ball xStar ε := by
    exact hTendsto.eventually (Metric.ball_mem_nhds xStar hε_pos)
  refine ⟨quadraticCoeff, hQuadraticCoeff_pos, hTail.mono ?_⟩
  intro k hxk
  have hxkPos : x k ∈ Metric.ball xStar δPos := by
    exact Metric.ball_subset_ball (by dsimp [ε]; exact min_le_left _ _) hxk
  have hxkG : x k ∈ Metric.ball xStar δG := by
    exact Metric.ball_subset_ball (by dsimp [ε]; exact le_trans (min_le_right _ _) (min_le_left _ _)) hxk
  have hxkInv : x k ∈ Metric.ball xStar δInv := by
    exact Metric.ball_subset_ball
      (by dsimp [ε]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      hxk
  have hxkTaylor : x k ∈ Metric.ball xStar δTaylor := by
    exact Metric.ball_subset_ball
      (by dsimp [ε]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      hxk
  have hPosDefk : (A (x k)).PosDef := hPosDefNear (x k) hxkPos
  have hAkUnit : IsUnit (A (x k)) := hPosDefk.isUnit
  have hInvNorm :
      ‖(A (x k))⁻¹‖ ≤ M := by
    have hxk_norm_le : ‖x k - xStar‖ ≤ ε := by
      have hxk_norm_lt : ‖x k - xStar‖ < ε := by
        simpa [Metric.mem_ball, dist_eq_norm] using hxk
      exact le_of_lt hxk_norm_lt
    have hInvDiffk :
        ‖(A (x k))⁻¹ - (A xStar)⁻¹‖ ≤ LI * ‖x k - xStar‖ :=
      hInvDiff (x k) xStar hxkInv hxStarInv
    calc
      ‖(A (x k))⁻¹‖ = ‖((A (x k))⁻¹ - (A xStar)⁻¹) + (A xStar)⁻¹‖ := by
        congr 1
        abel_nf
      _ ≤ ‖(A (x k))⁻¹ - (A xStar)⁻¹‖ + ‖(A xStar)⁻¹‖ := norm_add_le _ _
      _ ≤ LI * ‖x k - xStar‖ + ‖(A xStar)⁻¹‖ := by
        gcongr
      _ ≤ LI * ε + ‖(A xStar)⁻¹‖ := by
        gcongr
      _ = M := by
        dsimp [M]
        ring
  have hTaylork :
      ‖Matrix.toEuclideanLin (A (x k)) (x k - xStar) - g[r](x k) +
          Matrix.toEuclideanLin (S[r](x k)) (x k - xStar)‖ ≤
        CTaylor * ‖x k - xStar‖ ^ (2 : ℕ) :=
    hTaylor (x k) hxkTaylor
  have hPerturbDiff :
      ‖(A (x k))⁻¹ * S[r](x k) - (A xStar)⁻¹ * S[r](xStar)‖ ≤
        (M * LG + LI * ‖G[r](xStar)‖) * ‖x k - xStar‖ := by
    rw [invNormalMulCorrection_sub_eq_hessian_sub
      (r := r) (xStar := xStar) (y := x k) hAkUnit hAStarUnit]
    exact inverseNormalMatrixMulHessian_diff_le r xStar (x k) M LG LI
      (by positivity) (le_of_lt hLG_pos) (le_of_lt hLI_pos) hInvNorm
      (hGdiff (x k) xStar hxkG hxStarG)
      (hInvDiff (x k) xStar hxkInv hxStarInv)
  have hBaseLinear :
      ‖(A xStar)⁻¹ * S[r](xStar)‖ ≤ gaussNewtonLinearErrorCoefficient r xStar := by
    calc
      ‖(A xStar)⁻¹ * S[r](xStar)‖ ≤ ‖(A xStar)⁻¹‖ * ‖S[r](xStar)‖ := norm_mul_le _ _
      _ = gaussNewtonLinearErrorCoefficient r xStar := by
        rw [gaussNewtonLinearErrorCoefficient_eq]
  have hUpdate :
      x (k + 1) - xStar =
        Matrix.toEuclideanLin ((A (x k))⁻¹)
          (Matrix.toEuclideanLin (A (x k)) (x k - xStar) - g[r](x k)) :=
    gaussNewtonUpdateError_eq_inverseStepResidual r xStar (x k) (x (k + 1)) hAkUnit (hStep k)
  have hCorrectionDecomp :
      Matrix.toEuclideanLin ((A (x k))⁻¹)
          (Matrix.toEuclideanLin (A (x k)) (x k - xStar) - g[r](x k)) =
        Matrix.toEuclideanLin ((A (x k))⁻¹)
          (Matrix.toEuclideanLin (A (x k)) (x k - xStar) - g[r](x k) +
            Matrix.toEuclideanLin (S[r](x k)) (x k - xStar)) -
        Matrix.toEuclideanLin (((A (x k))⁻¹) * S[r](x k)) (x k - xStar) := by
    -- Separate the quadratic Taylor residual from the correction term before taking norms.
    calc
      Matrix.toEuclideanLin ((A (x k))⁻¹)
          (Matrix.toEuclideanLin (A (x k)) (x k - xStar) - g[r](x k))
          =
          Matrix.toEuclideanLin ((A (x k))⁻¹)
            ((Matrix.toEuclideanLin (A (x k)) (x k - xStar) - g[r](x k) +
                Matrix.toEuclideanLin (S[r](x k)) (x k - xStar)) -
              Matrix.toEuclideanLin (S[r](x k)) (x k - xStar)) := by
              congr 1
              abel_nf
      _ = Matrix.toEuclideanLin ((A (x k))⁻¹)
            (Matrix.toEuclideanLin (A (x k)) (x k - xStar) - g[r](x k) +
              Matrix.toEuclideanLin (S[r](x k)) (x k - xStar)) -
          Matrix.toEuclideanLin ((A (x k))⁻¹)
            (Matrix.toEuclideanLin (S[r](x k)) (x k - xStar)) := by
              rw [LinearMap.map_sub]
      _ = Matrix.toEuclideanLin ((A (x k))⁻¹)
            (Matrix.toEuclideanLin (A (x k)) (x k - xStar) - g[r](x k) +
              Matrix.toEuclideanLin (S[r](x k)) (x k - xStar)) -
          Matrix.toEuclideanLin (((A (x k))⁻¹) * S[r](x k)) (x k - xStar) := by
              rw [Matrix.toEuclideanLin_mul_apply]
  have hCorrectionNorm :
      ‖Matrix.toEuclideanLin (((A (x k))⁻¹) * S[r](x k)) (x k - xStar)‖ ≤
        gaussNewtonLinearErrorCoefficient r xStar * ‖x k - xStar‖ +
          (M * LG + LI * ‖G[r](xStar)‖) * ‖x k - xStar‖ ^ (2 : ℕ) := by
    have hBaseApply :
        ‖Matrix.toEuclideanLin ((A xStar)⁻¹ * S[r](xStar)) (x k - xStar)‖ ≤
          gaussNewtonLinearErrorCoefficient r xStar * ‖x k - xStar‖ := by
      calc
        ‖Matrix.toEuclideanLin ((A xStar)⁻¹ * S[r](xStar)) (x k - xStar)‖
            ≤ ‖(A xStar)⁻¹ * S[r](xStar)‖ * ‖x k - xStar‖ := by
                exact Matrix.l2_opNorm_mulVec ((A xStar)⁻¹ * S[r](xStar)) (x k - xStar)
        _ ≤ gaussNewtonLinearErrorCoefficient r xStar * ‖x k - xStar‖ := by
              exact mul_le_mul_of_nonneg_right hBaseLinear (norm_nonneg _)
    have hPerturbApply :
        ‖Matrix.toEuclideanLin
            (((A (x k))⁻¹ * S[r](x k)) - ((A xStar)⁻¹ * S[r](xStar))) (x k - xStar)‖ ≤
          (M * LG + LI * ‖G[r](xStar)‖) * ‖x k - xStar‖ ^ (2 : ℕ) := by
      calc
        ‖Matrix.toEuclideanLin
            (((A (x k))⁻¹ * S[r](x k)) - ((A xStar)⁻¹ * S[r](xStar))) (x k - xStar)‖
            ≤ ‖((A (x k))⁻¹ * S[r](x k)) - ((A xStar)⁻¹ * S[r](xStar))‖ * ‖x k - xStar‖ := by
                exact Matrix.l2_opNorm_mulVec
                  ((A (x k))⁻¹ * S[r](x k) - (A xStar)⁻¹ * S[r](xStar)) (x k - xStar)
        _ ≤ ((M * LG + LI * ‖G[r](xStar)‖) * ‖x k - xStar‖) * ‖x k - xStar‖ := by
              exact mul_le_mul_of_nonneg_right hPerturbDiff (norm_nonneg _)
        _ = (M * LG + LI * ‖G[r](xStar)‖) * ‖x k - xStar‖ ^ (2 : ℕ) := by
              ring
    calc
      ‖Matrix.toEuclideanLin (((A (x k))⁻¹) * S[r](x k)) (x k - xStar)‖
          = ‖Matrix.toEuclideanLin
                ((((A (x k))⁻¹ * S[r](x k)) - ((A xStar)⁻¹ * S[r](xStar))) +
                  ((A xStar)⁻¹ * S[r](xStar))) (x k - xStar)‖ := by
              congr 1
              abel_nf
      _ = ‖Matrix.toEuclideanLin
              (((A (x k))⁻¹ * S[r](x k)) - ((A xStar)⁻¹ * S[r](xStar))) (x k - xStar) +
            Matrix.toEuclideanLin ((A xStar)⁻¹ * S[r](xStar)) (x k - xStar)‖ := by
            rw [map_add, LinearMap.add_apply]
      _ ≤ ‖Matrix.toEuclideanLin
              (((A (x k))⁻¹ * S[r](x k)) - ((A xStar)⁻¹ * S[r](xStar))) (x k - xStar)‖ +
            ‖Matrix.toEuclideanLin ((A xStar)⁻¹ * S[r](xStar)) (x k - xStar)‖ := norm_add_le _ _
      _ ≤ (M * LG + LI * ‖G[r](xStar)‖) * ‖x k - xStar‖ ^ (2 : ℕ) +
            gaussNewtonLinearErrorCoefficient r xStar * ‖x k - xStar‖ := by
            exact add_le_add hPerturbApply hBaseApply
      _ = gaussNewtonLinearErrorCoefficient r xStar * ‖x k - xStar‖ +
            (M * LG + LI * ‖G[r](xStar)‖) * ‖x k - xStar‖ ^ (2 : ℕ) := by
            ring
  have hResidualNorm :
      ‖Matrix.toEuclideanLin ((A (x k))⁻¹)
          (Matrix.toEuclideanLin (A (x k)) (x k - xStar) - g[r](x k) +
            Matrix.toEuclideanLin (S[r](x k)) (x k - xStar))‖ ≤
        M * CTaylor * ‖x k - xStar‖ ^ (2 : ℕ) := by
    calc
      ‖Matrix.toEuclideanLin ((A (x k))⁻¹)
          (Matrix.toEuclideanLin (A (x k)) (x k - xStar) - g[r](x k) +
            Matrix.toEuclideanLin (S[r](x k)) (x k - xStar))‖
          ≤ ‖(A (x k))⁻¹‖ *
              ‖Matrix.toEuclideanLin (A (x k)) (x k - xStar) - g[r](x k) +
                  Matrix.toEuclideanLin (S[r](x k)) (x k - xStar)‖ := by
              exact Matrix.l2_opNorm_mulVec ((A (x k))⁻¹)
                (Matrix.toEuclideanLin (A (x k)) (x k - xStar) - g[r](x k) +
                  Matrix.toEuclideanLin (S[r](x k)) (x k - xStar))
      _ ≤ M * (CTaylor * ‖x k - xStar‖ ^ (2 : ℕ)) := by
            exact mul_le_mul hInvNorm hTaylork (norm_nonneg _) (by positivity)
      _ = M * CTaylor * ‖x k - xStar‖ ^ (2 : ℕ) := by
            ring
  -- Combine the linear estimate and the two
  -- quadratic perturbations.
  calc
    ‖x (k + 1) - xStar‖
        = ‖Matrix.toEuclideanLin ((A (x k))⁻¹)
            (Matrix.toEuclideanLin (A (x k)) (x k - xStar) - g[r](x k))‖ := by
              rw [hUpdate]
    _ = ‖Matrix.toEuclideanLin ((A (x k))⁻¹)
            (Matrix.toEuclideanLin (A (x k)) (x k - xStar) - g[r](x k) +
              Matrix.toEuclideanLin (S[r](x k)) (x k - xStar)) -
          Matrix.toEuclideanLin (((A (x k))⁻¹) * S[r](x k)) (x k - xStar)‖ := by
            rw [hCorrectionDecomp]
    _ ≤ ‖Matrix.toEuclideanLin ((A (x k))⁻¹)
            (Matrix.toEuclideanLin (A (x k)) (x k - xStar) - g[r](x k) +
              Matrix.toEuclideanLin (S[r](x k)) (x k - xStar))‖ +
          ‖Matrix.toEuclideanLin (((A (x k))⁻¹) * S[r](x k)) (x k - xStar)‖ := by
            exact norm_sub_le _ _
    _ ≤ M * CTaylor * ‖x k - xStar‖ ^ (2 : ℕ) +
          (gaussNewtonLinearErrorCoefficient r xStar * ‖x k - xStar‖ +
            (M * LG + LI * ‖G[r](xStar)‖) * ‖x k - xStar‖ ^ (2 : ℕ)) := by
            exact add_le_add hResidualNorm hCorrectionNorm
    _ = gaussNewtonLinearErrorCoefficient r xStar * ‖x k - xStar‖ +
          quadraticCoeff * ‖x k - xStar‖ ^ (2 : ℕ) := by
            dsimp [quadraticCoeff]
            ring

namespace GaussNewton

/-- The continuous linear action of the residual Jacobian in the standard Euclidean bases
is the Fréchet derivative. -/
private theorem jacobianClm_eq_fderiv
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    (Matrix.toEuclideanLin (J[r](x))).toContinuousLinearMap = fderiv ℝ r x := by
  ext v i
  have hToLin :
      Matrix.toLin
          (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
          (J[r](x)) v =
        (fderiv ℝ r x).toLinearMap v := by
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) => L v)
      (Matrix.toLin_toMatrix
        (v₁ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
        (v₂ := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis)
        ((fderiv ℝ r x).toLinearMap))
  exact congrArg (fun z : EuclideanSpace ℝ (Fin m) => z i)
    (by simpa [Matrix.toEuclideanLin_eq_toLin_orthonormal] using hToLin :
      Matrix.toEuclideanLin (J[r](x)) v = fderiv ℝ r x v)

/-- The explicit Gauss–Newton update subtracts the inverse normal matrix applied to the
least-squares gradient from the current point. -/
@[expose] def next (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  y - Matrix.toEuclideanLin ((gaussNewtonNormalMatrix r y)⁻¹) (g[r](y))

/-- At a point with a unit normal matrix, the Gauss–Newton normal equation uniquely determines
the successor as the explicit inverse update. -/
theorem solvesNormalEquation_iff_eq_next
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (y z : EuclideanSpace ℝ (Fin n))
    (hAy : IsUnit (gaussNewtonNormalMatrix r y)) :
    solvesGaussNewtonNormalEquation r y z ↔ z = next r y := by
  let A := gaussNewtonNormalMatrix r y
  rw [solvesGaussNewtonNormalEquation_iff]
  change Matrix.toEuclideanLin A (z - y) = -g[r](y) ↔ z = next r y
  constructor
  · intro hStep
    have hCancel :
        Matrix.toEuclideanLin (A⁻¹) (Matrix.toEuclideanLin A (z - y)) = z - y :=
      Matrix.toEuclideanLin_inv_toEuclideanCLM_apply A hAy (z - y)
    rw [hStep, map_neg] at hCancel
    unfold next
    change z = y - Matrix.toEuclideanLin (A⁻¹) (g[r](y))
    rw [sub_eq_add_neg, hCancel]
    abel
  · rintro rfl
    change Matrix.toEuclideanLin A ((y - Matrix.toEuclideanLin (A⁻¹) (g[r](y))) - y) =
      -g[r](y)
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hAy
    rw [show y - Matrix.toEuclideanLin (A⁻¹) (g[r](y)) - y =
      -Matrix.toEuclideanLin (A⁻¹) (g[r](y)) by abel,
      map_neg, Matrix.toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv A hdet,
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

/-- For a residual with `γ`-Lipschitz derivative on an open convex domain, the Taylor
remainder from `y` to `xStar` is bounded by `(γ / 2) * ‖y - xStar‖²`. -/
private theorem residualQuadraticRemainderBound
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (xStar : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (hOpen : IsOpen D) (hConvex : Convex ℝ D)
    (hResidualC2 : ContDiffOn ℝ 2 r D)
    (hJLipschitz :
      ∀ x ∈ D, ∀ y ∈ D,
        ‖(Matrix.toEuclideanLin
            (J[r](x) - J[r](y))).toContinuousLinearMap‖ ≤
          γ * ‖x - y‖)
    (hγ_nonneg : 0 ≤ γ)
    (hxStar : xStar ∈ D) :
    ∀ y : EuclideanSpace ℝ (Fin n), y ∈ D →
      ‖r xStar - r y - Matrix.toEuclideanLin (J[r](y)) (xStar - y)‖ ≤
        (γ / 2) * ‖y - xStar‖ ^ (2 : ℕ) := by
  intro y hy
  have hDiff : DifferentiableOn ℝ r D := hResidualC2.differentiableOn two_ne_zero
  have hLip :
      LipschitzOnWith (Real.toNNReal γ) (fderiv ℝ r) D := by
    refine
      LipschitzOnWith.of_dist_le'
        (s := D) (f := fun z : EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ r z) (K := γ) ?_
    intro u hu v hv
    calc
      dist (fderiv ℝ r u) (fderiv ℝ r v)
          = ‖fderiv ℝ r u - fderiv ℝ r v‖ := by
              simp [dist_eq_norm]
      _ = ‖(Matrix.toEuclideanLin (J[r](u) - J[r](v))).toContinuousLinearMap‖ := by
            rw [← jacobianClm_eq_fderiv (r := r) (x := u),
              ← jacobianClm_eq_fderiv (r := r) (x := v)]
            simp
      _ ≤ γ * dist u v := by
            simpa [dist_eq_norm] using hJLipschitz u hu v hv
  have hyEq : y + (xStar - y) = xStar := by
    abel_nf
  have hTaylor :=
    norm_sub_sub_fderiv_add_le_of_lipschitzOnWith
      D
      r
      y
      (xStar - y)
      (Real.toNNReal γ)
      hOpen
      hConvex
      hy
      hDiff
      hLip
      (by
        have hxd : y + (xStar - y) ∈ D := by
          simpa [hyEq] using hxStar
        exact hxd)
  have hnorm_rev : ‖xStar - y‖ = ‖y - xStar‖ := by
    rw [norm_sub_rev]
  calc
    ‖r xStar - r y - Matrix.toEuclideanLin (J[r](y)) (xStar - y)‖
        ≤ (γ / 2) * ‖xStar - y‖ ^ (2 : ℕ) := by
            have hAction :
                Matrix.toEuclideanLin (J[r](y)) (xStar - y) = fderiv ℝ r y (xStar - y) :=
              congrArg (fun f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) => f (xStar - y))
                (jacobianClm_eq_fderiv r y)
            simpa only [hyEq, hAction, Real.coe_toNNReal γ hγ_nonneg] using hTaylor
    _ = (γ / 2) * ‖y - xStar‖ ^ (2 : ℕ) := by
          rw [hnorm_rev]

/-- The least real spectral value of the normal matrix, when positive, is a lower
bound on its Euclidean quadratic form per squared norm. -/
private theorem normalMatrix_quadraticLower_at_stationary
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (xStar : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (hSmallest :
      IsLeast (spectrum ℝ (gaussNewtonNormalMatrix r xStar)) lam)
    (hlam_pos : 0 < lam) :
    ∀ u : EuclideanSpace ℝ (Fin n),
      lam * ‖u‖ ^ (2 : ℕ) ≤
        inner ℝ (Matrix.toEuclideanLin (gaussNewtonNormalMatrix r xStar) u) u := by
  let A : Matrix (Fin n) (Fin n) ℝ := gaussNewtonNormalMatrix r xStar
  have hPosSemidef : A.PosSemidef := by
    -- The root normal matrix is the Gram matrix `J(xStar)ᵀ * J(xStar)`.
    simpa [A, gaussNewtonNormalMatrix_eq, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self (J[r](xStar)))
  have hAUnit : IsUnit A := by
    -- A positive smallest spectral point excludes `0` from the spectrum.
    apply (spectrum.zero_notMem_iff ℝ).mp
    intro hZero
    exact (not_le_of_gt hlam_pos) (hSmallest.2 hZero)
  have hPosDef : A.PosDef := (Matrix.PosSemidef.posDef_iff_isUnit hPosSemidef).2 hAUnit
  have hLeastPosDef : IsLeast (Set.range hPosDef.isHermitian.eigenvalues) lam := by
    rwa [← hPosDef.isHermitian.spectrum_real_eq_range_eigenvalues]
  intro u
  by_cases hu : u = 0
  · -- The zero direction contributes zero on both sides.
    subst hu
    simp
  · have hRay :=
      leastPosDefEigenvalue_le_euclideanRayleighQuotient A hPosDef lam hLeastPosDef u hu
    have hu_sq_pos : 0 < ‖u‖ ^ (2 : ℕ) := by
      exact pow_pos (norm_pos_iff.mpr hu) 2
    -- Clear the positive denominator of the Rayleigh quotient inequality.
    exact (le_div_iff₀ hu_sq_pos).mp hRay

/-- The difference of two Gauss–Newton normal matrices splits into two terms linear
in the Jacobian difference. -/
private theorem normalMatrix_sub_eq
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (xStar y : EuclideanSpace ℝ (Fin n)) :
    gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar =
      (J[r](y)).transpose * (J[r](y) - J[r](xStar)) +
        (J[r](y) - J[r](xStar)).transpose * J[r](xStar) := by
  simp only [gaussNewtonNormalMatrix_eq, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- If the Jacobian operator norm is bounded by `α` and the Jacobian is
`γ`-Lipschitz, the normal matrix difference is bounded by `2 * α * γ` times the distance. -/
private theorem norm_normalMatrix_sub_le
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (xStar : EuclideanSpace ℝ (Fin n)) (α γ : ℝ)
    (hxStar : xStar ∈ D)
    (hJLipschitz :
      ∀ x ∈ D, ∀ y ∈ D,
        ‖(Matrix.toEuclideanLin
            (J[r](x) - J[r](y))).toContinuousLinearMap‖ ≤
          γ * ‖x - y‖)
    (hJBound :
      ∀ x : EuclideanSpace ℝ (Fin n), x ∈ D →
        ‖(Matrix.toEuclideanLin (J[r](x))).toContinuousLinearMap‖ ≤ α)
    (hγ_nonneg : 0 ≤ γ)
    (hα_nonneg : 0 ≤ α)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ D) :
    ‖gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar‖ ≤
      (2 * α * γ) * ‖y - xStar‖ := by
  let JY : Matrix (Fin m) (Fin n) ℝ := J[r](y)
  let JStar : Matrix (Fin m) (Fin n) ℝ := J[r](xStar)
  let Δ : Matrix (Fin m) (Fin n) ℝ := JY - JStar
  let d : ℝ := ‖y - xStar‖
  have hJY_bound :
      ‖JY‖ ≤ α := by
    have hBound := hJBound y hy
    simpa [Matrix.l2_opNorm_def, JY] using hBound
  have hJStar_bound :
      ‖JStar‖ ≤ α := by
    have hBound := hJBound xStar hxStar
    simpa [Matrix.l2_opNorm_def, JStar] using hBound
  have hΔ_bound :
      ‖Δ‖ ≤ γ * d := by
    have hLip := hJLipschitz y hy xStar hxStar
    simpa [Matrix.l2_opNorm_def, Δ, d] using hLip
  have hJYTranspose :
      ‖JY.transpose‖ = ‖JY‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, JY] using
      Matrix.l2_opNorm_conjTranspose JY
  have hΔTranspose :
      ‖Δ.transpose‖ = ‖Δ‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Δ] using
      Matrix.l2_opNorm_conjTranspose Δ
  have hTerm1 :
      ‖JY.transpose * Δ‖ ≤ α * (γ * d) := by
    calc
      ‖JY.transpose * Δ‖ ≤ ‖JY.transpose‖ * ‖Δ‖ := by
        simpa using Matrix.l2_opNorm_mul (JY.transpose) Δ
      _ = ‖JY‖ * ‖Δ‖ := by rw [hJYTranspose]
      _ ≤ α * ‖Δ‖ := by
            exact mul_le_mul_of_nonneg_right hJY_bound (norm_nonneg _)
      _ ≤ α * (γ * d) := by
            exact mul_le_mul_of_nonneg_left hΔ_bound hα_nonneg
  have hTerm2 :
      ‖Δ.transpose * JStar‖ ≤ (γ * d) * α := by
    calc
      ‖Δ.transpose * JStar‖ ≤ ‖Δ.transpose‖ * ‖JStar‖ := by
        simpa using Matrix.l2_opNorm_mul (Δ.transpose) JStar
      _ = ‖Δ‖ * ‖JStar‖ := by rw [hΔTranspose]
      _ ≤ (γ * d) * ‖JStar‖ := by
            exact mul_le_mul_of_nonneg_right hΔ_bound (norm_nonneg _)
      _ ≤ (γ * d) * α := by
            exact mul_le_mul_of_nonneg_left hJStar_bound (by positivity)
  calc
    ‖gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar‖
        = ‖JY.transpose * Δ + Δ.transpose * JStar‖ := by
            simpa [JY, JStar, Δ] using
              congrArg norm
                (normalMatrix_sub_eq (r := r) (xStar := xStar) (y := y))
    _ ≤ ‖JY.transpose * Δ‖ + ‖Δ.transpose * JStar‖ := norm_add_le _ _
    _ ≤ α * (γ * d) + (γ * d) * α := by
          exact add_le_add hTerm1 hTerm2
    _ = (2 * α * γ) * d := by
          ring

/-- On the gap-controlled radius, the quadratic error term is at most the
remaining linear error allowance. -/
private theorem quadraticTerm_le_of_error_le_radius
    (lam σ α γ c d : ℝ)
    (hd_nonneg : 0 ≤ d)
    (hlam_pos : 0 < lam)
    (hα_nonneg : 0 ≤ α)
    (hγ_nonneg : 0 ≤ γ)
    (hc_lower : 1 < c)
    (hd_le : d ≤ (lam - c * σ) / (c * α * γ + 1)) :
    (c * α * γ / (2 * lam)) * d ^ (2 : ℕ) ≤
      ((lam - c * σ) / (2 * lam)) * d := by
  have hc_pos : 0 < c := lt_trans zero_lt_one hc_lower
  have hcoeff_nonneg : 0 ≤ c * α * γ := by
    positivity
  have hden_pos : 0 < c * α * γ + 1 := by
    positivity
  have hscaled :
      d * (c * α * γ + 1) ≤ lam - c * σ := by
    exact (le_div_iff₀ hden_pos).mp hd_le
  have hcoeff_le :
      c * α * γ * d ≤ d * (c * α * γ + 1) := by
    have htmp :
        d * (c * α * γ) ≤ d * (c * α * γ + 1) := by
      exact mul_le_mul_of_nonneg_left (by nlinarith) hd_nonneg
    simpa [mul_assoc, mul_left_comm, mul_comm] using htmp
  have hmain :
      c * α * γ * d ≤ lam - c * σ := by
    exact le_trans hcoeff_le hscaled
  -- Convert the scalar absorber inequality into the contraction coefficient.
  have hscale_nonneg : 0 ≤ d / (2 * lam) := by
    positivity
  have hscaled_final :
      (c * α * γ * d) * (d / (2 * lam)) ≤
        (lam - c * σ) * (d / (2 * lam)) := by
    exact mul_le_mul_of_nonneg_right hmain hscale_nonneg
  simpa [pow_two, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hscaled_final

set_option maxHeartbeats 1200000 in
/-- An inverse normal-matrix bound of `c / lam` on the working ball gives a
linear-plus-quadratic estimate for the next error and a separate linear contraction bound. -/
private theorem next_error_bounds
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (xStar : EuclideanSpace ℝ (Fin n))
    (lam σ α γ c ε : ℝ)
    (hOpen : IsOpen D)
    (hConvex : Convex ℝ D)
    (hxStar : xStar ∈ D)
    (hResidualC2 : ContDiffOn ℝ 2 r D)
    (hJBound :
      ∀ x : EuclideanSpace ℝ (Fin n), x ∈ D →
        ‖(Matrix.toEuclideanLin (J[r](x))).toContinuousLinearMap‖ ≤ α)
    (hStationary : g[r](xStar) = 0)
    (hResidualLinearization :
      ∀ x : EuclideanSpace ℝ (Fin n), x ∈ D →
        ‖Matrix.toEuclideanLin
            ((J[r](x) - J[r](xStar))ᵀ) (r xStar)‖ ≤
          σ * ‖x - xStar‖)
    (hJLipschitz :
      ∀ x ∈ D, ∀ y ∈ D,
        ‖(Matrix.toEuclideanLin
            (J[r](x) - J[r](y))).toContinuousLinearMap‖ ≤
          γ * ‖x - y‖)
    (hγ_nonneg : 0 ≤ γ)
    (hlam_pos : 0 < lam)
    (hc_lower : 1 < c)
    (hGapRadius :
      ε ≤ (lam - c * σ) / (c * α * γ + 1))
    {y : EuclideanSpace ℝ (Fin n)}
    (hyD : y ∈ D)
    (hyBall : y ∈ Metric.ball xStar ε)
    (hAy : IsUnit (gaussNewtonNormalMatrix r y))
    (hInvNorm : ‖(gaussNewtonNormalMatrix r y)⁻¹‖ ≤ c / lam) :
    let yNext := next r y
    ‖yNext - xStar‖ ≤
        (c * σ / lam) * ‖y - xStar‖ +
          (c * α * γ / (2 * lam)) * ‖y - xStar‖ ^ (2 : ℕ) ∧
      ‖yNext - xStar‖ ≤
        ((c * σ + lam) / (2 * lam)) * ‖y - xStar‖ := by
  let A : Matrix (Fin n) (Fin n) ℝ := gaussNewtonNormalMatrix r y
  let JY : Matrix (Fin m) (Fin n) ℝ := J[r](y)
  let JStar : Matrix (Fin m) (Fin n) ℝ := J[r](xStar)
  let yNext := next r y
  let remainder : EuclideanSpace ℝ (Fin m) :=
    r xStar - r y - Matrix.toEuclideanLin JY (xStar - y)
  have hc_pos : 0 < c := lt_trans zero_lt_one hc_lower
  have hα_nonneg : 0 ≤ α := by
    exact (norm_nonneg _).trans (hJBound xStar hxStar)
  have hyNorm_lt : ‖y - xStar‖ < ε := by
    simpa [Metric.mem_ball, dist_eq_norm] using hyBall
  have hyNorm_le : ‖y - xStar‖ ≤ ε := le_of_lt hyNorm_lt
  have hGap :
      ‖y - xStar‖ ≤ (lam - c * σ) / (c * α * γ + 1) := by
    exact le_trans hyNorm_le hGapRadius
  have hLinearTerm :
      ‖Matrix.toEuclideanLin ((JY - JStar)ᵀ) (r xStar)‖ ≤
        σ * ‖y - xStar‖ := by
    exact hResidualLinearization y hyD
  have hRemainder :
      ‖remainder‖ ≤ (γ / 2) * ‖y - xStar‖ ^ (2 : ℕ) := by
    exact residualQuadraticRemainderBound D r xStar γ hOpen hConvex hResidualC2
      hJLipschitz hγ_nonneg hxStar y hyD
  have hJTransposeNorm :
      ‖JY.transpose‖ = ‖JY‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose JY
  have hJTransposeBound :
      ‖JY.transpose‖ ≤ α := by
    rw [hJTransposeNorm]
    exact hJBound y hyD
  have hRemainderImage :
      ‖Matrix.toEuclideanLin JY.transpose remainder‖ ≤
        α * ((γ / 2) * ‖y - xStar‖ ^ (2 : ℕ)) := by
    calc
      ‖Matrix.toEuclideanLin JY.transpose remainder‖
          ≤ ‖JY.transpose‖ * ‖remainder‖ := Matrix.l2_opNorm_mulVec JY.transpose remainder
      _ ≤ α * ‖remainder‖ := by
            exact mul_le_mul_of_nonneg_right hJTransposeBound (norm_nonneg _)
      _ ≤ α * ((γ / 2) * ‖y - xStar‖ ^ (2 : ℕ)) := by
            exact mul_le_mul_of_nonneg_left hRemainder hα_nonneg
  have hRemainder_expand :
      Matrix.toEuclideanLin JY.transpose remainder =
        Matrix.toEuclideanLin JY.transpose (r xStar) - g[r](y) +
          Matrix.toEuclideanLin A (y - xStar) := by
    have hAlt :
        remainder = r xStar - r y + Matrix.toEuclideanLin JY (y - xStar) := by
      dsimp [remainder]
      rw [show xStar - y = -(y - xStar) by abel_nf, map_neg]
      abel_nf
    -- Rewrite the Taylor remainder into the normal-equation error term used by the one-step estimate.
    calc
      Matrix.toEuclideanLin JY.transpose remainder
          = Matrix.toEuclideanLin JY.transpose
              (r xStar - r y + Matrix.toEuclideanLin JY (y - xStar)) := by
                rw [hAlt]
      _ = Matrix.toEuclideanLin JY.transpose (r xStar - r y) +
            Matrix.toEuclideanLin JY.transpose (Matrix.toEuclideanLin JY (y - xStar)) := by
              rw [LinearMap.map_add]
      _ = (Matrix.toEuclideanLin JY.transpose (r xStar) -
            Matrix.toEuclideanLin JY.transpose (r y)) +
            Matrix.toEuclideanLin JY.transpose (Matrix.toEuclideanLin JY (y - xStar)) := by
              rw [LinearMap.map_sub]
      _ = Matrix.toEuclideanLin JY.transpose (r xStar) - g[r](y) +
            Matrix.toEuclideanLin A (y - xStar) := by
              rw [Matrix.toEuclideanLin_mul_apply]
              change _ = _ - Matrix.toEuclideanLin JY.transpose (r y) +
                Matrix.toEuclideanLin (gaussNewtonNormalMatrix r y) (y - xStar)
              rw [gaussNewtonNormalMatrix_eq]
  have hStationary_split :
      -Matrix.toEuclideanLin ((JY - JStar)ᵀ) (r xStar) +
          Matrix.toEuclideanLin JY.transpose (r xStar) =
        0 := by
    have hSplit :
        Matrix.toEuclideanLin JY.transpose (r xStar) =
          Matrix.toEuclideanLin ((JY - JStar)ᵀ) (r xStar) +
            Matrix.toEuclideanLin JStar.transpose (r xStar) := by
      have hMat :
          JY.transpose = ((JY - JStar)ᵀ) + JStar.transpose := by
        rw [Matrix.transpose_sub, sub_add_cancel]
      calc
        Matrix.toEuclideanLin JY.transpose (r xStar)
            = Matrix.toEuclideanLin (((JY - JStar)ᵀ) + JStar.transpose) (r xStar) := by
                rw [hMat]
        _ = Matrix.toEuclideanLin ((JY - JStar)ᵀ) (r xStar) +
              Matrix.toEuclideanLin JStar.transpose (r xStar) := by
              rw [map_add, LinearMap.add_apply]
    calc
      -Matrix.toEuclideanLin ((JY - JStar)ᵀ) (r xStar) +
          Matrix.toEuclideanLin JY.transpose (r xStar)
          = -Matrix.toEuclideanLin ((JY - JStar)ᵀ) (r xStar) +
              (Matrix.toEuclideanLin ((JY - JStar)ᵀ) (r xStar) +
                Matrix.toEuclideanLin JStar.transpose (r xStar)) := by
                  rw [hSplit]
      _ = Matrix.toEuclideanLin JStar.transpose (r xStar) := by
            abel_nf
      _ = g[r](xStar) := by
            rfl
      _ = 0 := hStationary
  have hBracket :
      -Matrix.toEuclideanLin ((JY - JStar)ᵀ) (r xStar) +
          Matrix.toEuclideanLin JY.transpose remainder =
        Matrix.toEuclideanLin A (y - xStar) - g[r](y) := by
    -- Combine the stationary part and the quadratic Taylor remainder into the normal-equation error term.
    calc
      -Matrix.toEuclideanLin ((JY - JStar)ᵀ) (r xStar) +
          Matrix.toEuclideanLin JY.transpose remainder
          = -Matrix.toEuclideanLin ((JY - JStar)ᵀ) (r xStar) +
              (Matrix.toEuclideanLin JY.transpose (r xStar) - g[r](y) +
                Matrix.toEuclideanLin A (y - xStar)) := by
                  rw [hRemainder_expand]
      _ = (-Matrix.toEuclideanLin ((JY - JStar)ᵀ) (r xStar) +
            Matrix.toEuclideanLin JY.transpose (r xStar)) +
            (-g[r](y) + Matrix.toEuclideanLin A (y - xStar)) := by
            abel_nf
      _ = Matrix.toEuclideanLin A (y - xStar) - g[r](y) := by
            rw [hStationary_split]
            abel_nf
  have hBracketNorm :
      ‖Matrix.toEuclideanLin A (y - xStar) - g[r](y)‖ ≤
        σ * ‖y - xStar‖ + (α * γ / 2) * ‖y - xStar‖ ^ (2 : ℕ) := by
    calc
      ‖Matrix.toEuclideanLin A (y - xStar) - g[r](y)‖
          = ‖-Matrix.toEuclideanLin ((JY - JStar)ᵀ) (r xStar) +
              Matrix.toEuclideanLin JY.transpose remainder‖ := by
                rw [hBracket]
      _ ≤ ‖-Matrix.toEuclideanLin ((JY - JStar)ᵀ) (r xStar)‖ +
            ‖Matrix.toEuclideanLin JY.transpose remainder‖ := norm_add_le _ _
      _ = ‖Matrix.toEuclideanLin ((JY - JStar)ᵀ) (r xStar)‖ +
            ‖Matrix.toEuclideanLin JY.transpose remainder‖ := by
            rw [norm_neg]
      _ ≤ σ * ‖y - xStar‖ +
            α * ((γ / 2) * ‖y - xStar‖ ^ (2 : ℕ)) := by
              exact add_le_add hLinearTerm hRemainderImage
      _ = σ * ‖y - xStar‖ + (α * γ / 2) * ‖y - xStar‖ ^ (2 : ℕ) := by
            ring
  have hFirst :
      ‖yNext - xStar‖ ≤
        (c * σ / lam) * ‖y - xStar‖ +
          (c * α * γ / (2 * lam)) * ‖y - xStar‖ ^ (2 : ℕ) := by
    -- Rewrite the explicit update first, then consume the normal-equation error term bounds termwise.
    calc
      ‖yNext - xStar‖
          = ‖Matrix.toEuclideanLin (A⁻¹)
              (Matrix.toEuclideanLin A (y - xStar) - g[r](y))‖ := by
                exact congrArg norm (gaussNewtonUpdateError_eq_inverseStepResidual
                  r xStar y yNext hAy ((solvesNormalEquation_iff_eq_next r y yNext hAy).2 rfl))
      _ ≤ ‖A⁻¹‖ * ‖Matrix.toEuclideanLin A (y - xStar) - g[r](y)‖ := by
            exact Matrix.l2_opNorm_mulVec A⁻¹ (Matrix.toEuclideanLin A (y - xStar) - g[r](y))
      _ ≤ (c / lam) *
            (σ * ‖y - xStar‖ + (α * γ / 2) * ‖y - xStar‖ ^ (2 : ℕ)) := by
            exact mul_le_mul hInvNorm hBracketNorm (norm_nonneg _) (by positivity)
      _ = (c * σ / lam) * ‖y - xStar‖ +
            (c * α * γ / (2 * lam)) * ‖y - xStar‖ ^ (2 : ℕ) := by
            ring
  have hSecond :
      ‖yNext - xStar‖ ≤
        ((c * σ + lam) / (2 * lam)) * ‖y - xStar‖ := by
    calc
      ‖yNext - xStar‖
          ≤ (c * σ / lam) * ‖y - xStar‖ +
              (c * α * γ / (2 * lam)) * ‖y - xStar‖ ^ (2 : ℕ) := hFirst
      _ ≤ (c * σ / lam) * ‖y - xStar‖ +
            ((lam - c * σ) / (2 * lam)) * ‖y - xStar‖ := by
              exact add_le_add le_rfl
                (quadraticTerm_le_of_error_le_radius lam σ α γ c ‖y - xStar‖
                  (norm_nonneg _) hlam_pos hα_nonneg hγ_nonneg hc_lower hGap)
      _ = ((c * σ + lam) / (2 * lam)) * ‖y - xStar‖ := by
            ring
  exact ⟨hFirst, hSecond⟩

set_option maxHeartbeats 800000 in
/-- On a sufficiently small ball inside `D`, the Gauss–Newton normal matrices
are units and their inverse operator norms are bounded by `c / lam`. -/
private theorem exists_ball_normalMatrix_inverse_bound
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (xStar : EuclideanSpace ℝ (Fin n)) (lam α γ c : ℝ)
    (hOpen : IsOpen D)
    (hxStar : xStar ∈ D)
    (hJLipschitz :
      ∀ x ∈ D, ∀ y ∈ D,
        ‖(Matrix.toEuclideanLin
            (J[r](x) - J[r](y))).toContinuousLinearMap‖ ≤
          γ * ‖x - y‖)
    (hJBound :
      ∀ x : EuclideanSpace ℝ (Fin n), x ∈ D →
        ‖(Matrix.toEuclideanLin (J[r](x))).toContinuousLinearMap‖ ≤ α)
    (hSmallest :
      IsLeast (spectrum ℝ (gaussNewtonNormalMatrix r xStar)) lam)
    (hγ_nonneg : 0 ≤ γ)
    (hα_nonneg : 0 ≤ α)
    (hlam_pos : 0 < lam)
    (hc_lower : 1 < c) :
    ∃ ε1 > 0, ∀ y : EuclideanSpace ℝ (Fin n), y ∈ Metric.ball xStar ε1 →
        y ∈ D ∧ IsUnit (gaussNewtonNormalMatrix r y) ∧
        ‖(gaussNewtonNormalMatrix r y)⁻¹‖ ≤ c / lam := by
  let τ : ℝ := lam * (c - 1) / c
  have hc_pos : 0 < c := lt_trans zero_lt_one hc_lower
  have hτ_pos : 0 < τ := by
    dsimp [τ]
    positivity
  rcases Metric.mem_nhds_iff.mp (hOpen.mem_nhds hxStar) with ⟨εD, hεD_pos, hεD_ball⟩
  let εPert : ℝ := τ / (2 * α * γ + 1)
  let ε1 : ℝ := min εD εPert
  have hεPert_pos : 0 < εPert := by
    dsimp [εPert]
    positivity
  have hε1_pos : 0 < ε1 := by
    exact lt_min hεD_pos hεPert_pos
  refine ⟨ε1, hε1_pos, ?_⟩
  intro y hyBall
  have hyD : y ∈ D := by
    exact hεD_ball (Metric.ball_subset_ball (min_le_left _ _) hyBall)
  have hyNorm_lt : ‖y - xStar‖ < ε1 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hyBall
  have hyNorm_le : ‖y - xStar‖ ≤ ε1 := le_of_lt hyNorm_lt
  have hPerturb :
      ‖gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar‖ ≤ τ := by
    calc
      ‖gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar‖
          ≤ (2 * α * γ) * ‖y - xStar‖ := by
            exact norm_normalMatrix_sub_le D r xStar α γ hxStar
              hJLipschitz hJBound hγ_nonneg hα_nonneg hyD
      _ ≤ (2 * α * γ) * ε1 := by
            gcongr
      _ ≤ (2 * α * γ) * εPert := by
            exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ ≤ τ := by
            have hcoeff_le : 2 * α * γ ≤ 2 * α * γ + 1 := by
              nlinarith
            have hmul :
                (2 * α * γ) * εPert ≤ (2 * α * γ + 1) * εPert := by
              exact mul_le_mul_of_nonneg_right hcoeff_le (le_of_lt hεPert_pos)
            have hscale :
                (2 * α * γ + 1) * εPert = τ := by
              dsimp [εPert]
              field_simp
            exact le_trans hmul (by simpa [hscale])
  have hLower :
      ∀ u : EuclideanSpace ℝ (Fin n),
        (lam / c) * ‖u‖ ^ (2 : ℕ) ≤
          inner ℝ (Matrix.toEuclideanLin (gaussNewtonNormalMatrix r y) u) u := by
    intro u
    have hRootLower :=
      normalMatrix_quadraticLower_at_stationary r xStar lam hSmallest hlam_pos u
    have hPerturbInner :
        -‖gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar‖ * ‖u‖ ^ (2 : ℕ) ≤
          inner ℝ
            (Matrix.toEuclideanLin
              (gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar) u) u := by
      have hAbs :
          |inner ℝ
              (Matrix.toEuclideanLin
                (gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar) u) u|
            ≤ ‖gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar‖ *
                ‖u‖ ^ (2 : ℕ) := by
        calc
          |inner ℝ
              (Matrix.toEuclideanLin
                (gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar) u) u|
              ≤ ‖Matrix.toEuclideanLin
                    (gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar) u‖ * ‖u‖ := by
                  exact abs_real_inner_le_norm _ _
          _ ≤ (‖gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar‖ * ‖u‖) * ‖u‖ := by
                exact mul_le_mul_of_nonneg_right
                  (Matrix.l2_opNorm_mulVec (gaussNewtonNormalMatrix r y -
                    gaussNewtonNormalMatrix r xStar) u) (norm_nonneg u)
          _ = ‖gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar‖ *
                ‖u‖ ^ (2 : ℕ) := by
                ring
      simpa [neg_mul] using neg_le_of_abs_le hAbs
    have hInnerSplit :
        inner ℝ (Matrix.toEuclideanLin (gaussNewtonNormalMatrix r y) u) u =
          inner ℝ (Matrix.toEuclideanLin (gaussNewtonNormalMatrix r xStar) u) u +
            inner ℝ
              (Matrix.toEuclideanLin
                (gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar) u) u := by
      have hSplitAction :
          Matrix.toEuclideanLin (gaussNewtonNormalMatrix r y) u =
            Matrix.toEuclideanLin (gaussNewtonNormalMatrix r xStar) u +
              Matrix.toEuclideanLin
                (gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar) u := by
        calc
          Matrix.toEuclideanLin (gaussNewtonNormalMatrix r y) u
              = Matrix.toEuclideanLin
                  (gaussNewtonNormalMatrix r xStar +
                    (gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar)) u := by
                      congr 1
                      ext i j
                      simp [sub_eq_add_neg]
          _ = Matrix.toEuclideanLin (gaussNewtonNormalMatrix r xStar) u +
                Matrix.toEuclideanLin
                  (gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar) u := by
                    rw [map_add, LinearMap.add_apply]
      rw [hSplitAction, inner_add_left]
    have hCoeff :
        lam / c ≤ lam - ‖gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar‖ := by
      have hτ_eq : τ = lam - lam / c := by
        dsimp [τ]
        field_simp [hc_pos.ne']
      rw [hτ_eq] at hPerturb
      nlinarith
    have hCoeffMul :
        (lam / c) * ‖u‖ ^ (2 : ℕ) ≤
          (lam - ‖gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar‖) *
            ‖u‖ ^ (2 : ℕ) := by
      exact mul_le_mul_of_nonneg_right hCoeff (by positivity)
    calc
      (lam / c) * ‖u‖ ^ (2 : ℕ)
          ≤ (lam - ‖gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar‖) *
              ‖u‖ ^ (2 : ℕ) := hCoeffMul
      _ = lam * ‖u‖ ^ (2 : ℕ) +
            (-‖gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar‖) *
              ‖u‖ ^ (2 : ℕ) := by
            ring
      _ ≤ inner ℝ (Matrix.toEuclideanLin (gaussNewtonNormalMatrix r xStar) u) u +
            inner ℝ
              (Matrix.toEuclideanLin
                (gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar) u) u := by
            linarith
      _ = inner ℝ (Matrix.toEuclideanLin (gaussNewtonNormalMatrix r y) u) u := by
            rw [hInnerSplit]
  have hUnitAndBound :=
    Matrix.isUnit_and_inv_opNorm_le_of_quadratic_lower
      (A := gaussNewtonNormalMatrix r y) (μ := lam / c)
      (by positivity) hLower
  have hInvRewrite : 1 / (lam / c) = c / lam := by
    field_simp [hc_pos.ne', hlam_pos.ne']
  refine ⟨hyD, hUnitAndBound.1, ?_⟩
  simpa [hInvRewrite] using hUnitAndBound.2

/-- Let `r` be a twice continuously differentiable residual on an open convex set `D`
with Jacobian bounded by `α` and Lipschitz constant `γ`. Suppose `xStar` is stationary,
`lam` is the least spectral value of its normal matrix, and the residual-weighted
transpose Jacobian variation is bounded by `σ` times the distance to `xStar`.
If `0 ≤ σ`, `1 < c`, and `c * σ < lam`, a single positive radius works for all
starting points in its ball. Each normal-equation orbit stays in `D`, converges
linearly to `xStar`, satisfies the stated linear-plus-quadratic and contraction
bounds at every step, and strictly decreases the error away from `xStar`. -/
theorem exists_linearConvergence_of_smallestEigenvalueGap
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (xStar : EuclideanSpace ℝ (Fin n)) (lam σ α γ c : ℝ)
    (hOpen : IsOpen D)
    (hConvex : Convex ℝ D)
    (hxStar : xStar ∈ D)
    (hResidualC2 : ContDiffOn ℝ 2 r D)
    (hJLipschitz :
      ∀ x ∈ D, ∀ y ∈ D,
        ‖(Matrix.toEuclideanLin
            (J[r](x) - J[r](y))).toContinuousLinearMap‖ ≤
          γ * ‖x - y‖)
    (hJBound :
      ∀ x : EuclideanSpace ℝ (Fin n), x ∈ D →
        ‖(Matrix.toEuclideanLin (J[r](x))).toContinuousLinearMap‖ ≤ α)
    (hσ_nonneg : 0 ≤ σ)
    (hStationary : g[r](xStar) = 0)
    (hSmallest :
      IsLeast (spectrum ℝ (gaussNewtonNormalMatrix r xStar)) lam)
    (hResidualLinearization :
      ∀ x : EuclideanSpace ℝ (Fin n), x ∈ D →
        ‖Matrix.toEuclideanLin
            ((J[r](x) - J[r](xStar))ᵀ) (r xStar)‖ ≤
          σ * ‖x - xStar‖)
    (hc_lower : 1 < c)
    (hc_upper : c * σ < lam) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ x0 : EuclideanSpace ℝ (Fin n), x0 ∈ Metric.ball xStar ε →
        ∃ x : ℕ → EuclideanSpace ℝ (Fin n),
          x 0 = x0 ∧
            (∀ k : ℕ, x k ∈ D) ∧
            (∀ k : ℕ, solvesGaussNewtonNormalEquation r (x k) (x (k + 1))) ∧
            HasLinearConvergenceTo x xStar ∧
            (∀ k : ℕ,
              ‖x (k + 1) - xStar‖ ≤
                (c * σ / lam) * ‖x k - xStar‖ +
                  (c * α * γ / (2 * lam)) * ‖x k - xStar‖ ^ (2 : ℕ)) ∧
            (∀ k : ℕ,
              ‖x (k + 1) - xStar‖ ≤
                ((c * σ + lam) / (2 * lam)) * ‖x k - xStar‖) ∧
            ∀ k : ℕ, x k ≠ xStar → ‖x (k + 1) - xStar‖ < ‖x k - xStar‖ := by
  classical
  have hc_pos : 0 < c := lt_trans zero_lt_one hc_lower
  have hlam_pos : 0 < lam := by
    nlinarith
  have hα_nonneg : 0 ≤ α := by
    have hBound := hJBound xStar hxStar
    nlinarith [norm_nonneg ((Matrix.toEuclideanLin (J[r](xStar))).toContinuousLinearMap)]
  have hγ_nonneg : 0 ≤ γ := by
    rcases Metric.mem_nhds_iff.mp (hOpen.mem_nhds hxStar) with ⟨ρ, hρ_pos, hρ_ball⟩
    have hHermitian : (gaussNewtonNormalMatrix r xStar).IsHermitian := by
      rw [gaussNewtonNormalMatrix_eq, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.posSemidef_conjTranspose_mul_self (J[r](xStar))).isHermitian
    have hEigenvalue : lam ∈ Set.range hHermitian.eigenvalues := by
      rw [← hHermitian.spectrum_real_eq_range_eigenvalues]
      exact hSmallest.1
    obtain ⟨i, _⟩ := hEigenvalue
    let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ i
    let y : EuclideanSpace ℝ (Fin n) := xStar + (ρ / 2) • e
    have he_norm : ‖e‖ = 1 := by
      dsimp [e]
      simpa using (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one i
    have hyNorm : ‖y - xStar‖ = ρ / 2 := by
      calc
        ‖y - xStar‖ = ‖(ρ / 2) • e‖ := by
          dsimp [y]
          congr 1
          abel_nf
        _ = |ρ / 2| * ‖e‖ := norm_smul _ _
        _ = ρ / 2 := by
          rw [he_norm, abs_of_pos (by positivity)]
          simp
    have hyBall : y ∈ Metric.ball xStar ρ := by
      simpa [Metric.mem_ball, dist_eq_norm, hyNorm] using half_lt_self hρ_pos
    have hyD : y ∈ D := hρ_ball hyBall
    have hyNormPos : 0 < ‖y - xStar‖ := by
      rw [hyNorm]
      positivity
    have hLip := hJLipschitz y hyD xStar hxStar
    have hprod_nonneg : 0 ≤ γ * ‖y - xStar‖ := by
      exact le_trans (norm_nonneg _) hLip
    nlinarith
  rcases exists_ball_normalMatrix_inverse_bound D r xStar lam α γ c hOpen hxStar
      hJLipschitz hJBound hSmallest hγ_nonneg hα_nonneg hlam_pos hc_lower with
    ⟨εInv, hεInv_pos, hInvControl⟩
  let εGap : ℝ := (lam - c * σ) / (c * α * γ + 1)
  let ε : ℝ := min εInv εGap
  have hεGap_pos : 0 < εGap := by
    dsimp [εGap]
    have hnum_pos : 0 < lam - c * σ := by
      nlinarith
    positivity
  have hε_pos : 0 < ε := by
    exact lt_min hεInv_pos hεGap_pos
  let q : ℝ := (c * σ + lam) / (2 * lam)
  have hq_pos : 0 < q := by
    dsimp [q]
    positivity
  have hq_lt_one : q < 1 := by
    have hnum_lt : c * σ + lam < 2 * lam := by
      nlinarith
    dsimp [q]
    have hnum_lt' : c * σ + lam < 1 * (2 * lam) := by
      simpa using hnum_lt
    exact (div_lt_iff₀ (by positivity : 0 < 2 * lam)).2 hnum_lt'
  refine ⟨ε, hε_pos, ?_⟩
  intro x0 hx0
  let x : ℕ → EuclideanSpace ℝ (Fin n) := Nat.rec x0 fun _ xk ↦ next r xk
  have hx_zero : x 0 = x0 := rfl
  have hx_succ (k : ℕ) : x (k + 1) = next r (x k) := rfl
  have hBall : ∀ k : ℕ, x k ∈ Metric.ball xStar ε := by
    intro k
    induction k with
    | zero =>
        simpa [x] using hx0
    | succ k hk =>
        have hkInvBall : x k ∈ Metric.ball xStar εInv := by
          exact Metric.ball_subset_ball (min_le_left _ _) hk
        have hkData := hInvControl (x k) hkInvBall
        have hkStep :=
          next_error_bounds D r xStar lam σ α γ c ε
            hOpen hConvex hxStar hResidualC2 hJBound hStationary
            hResidualLinearization hJLipschitz hγ_nonneg hlam_pos hc_lower
            (min_le_right _ _) hkData.1 hk hkData.2.1 hkData.2.2
        have hkNextNorm :
            ‖x (k + 1) - xStar‖ ≤ q * ‖x k - xStar‖ := by
          simpa only [hx_succ k, q] using hkStep.2
        have hkNormLt : ‖x k - xStar‖ < ε := by
          simpa [Metric.mem_ball, dist_eq_norm] using hk
        have hkNextLt : q * ‖x k - xStar‖ < ε := by
          nlinarith [hkNormLt, norm_nonneg (x k - xStar), hq_pos, hq_lt_one]
        simpa [Metric.mem_ball, dist_eq_norm] using lt_of_le_of_lt hkNextNorm hkNextLt
  have hD : ∀ k : ℕ, x k ∈ D := by
    intro k
    exact (hInvControl (x k) (Metric.ball_subset_ball (min_le_left _ _) (hBall k))).1
  have hStep :
      ∀ k : ℕ, solvesGaussNewtonNormalEquation r (x k) (x (k + 1)) := by
    intro k
    have hkData := hInvControl (x k) (Metric.ball_subset_ball (min_le_left _ _) (hBall k))
    exact (solvesNormalEquation_iff_eq_next r (x k) (x (k + 1)) hkData.2.1).2 (hx_succ k)
  have hBound1 :
      ∀ k : ℕ,
        ‖x (k + 1) - xStar‖ ≤
          (c * σ / lam) * ‖x k - xStar‖ +
            (c * α * γ / (2 * lam)) * ‖x k - xStar‖ ^ (2 : ℕ) := by
    intro k
    have hkData := hInvControl (x k) (Metric.ball_subset_ball (min_le_left _ _) (hBall k))
    simpa [hx_succ k] using
      (next_error_bounds D r xStar lam σ α γ c ε
        hOpen hConvex hxStar hResidualC2 hJBound hStationary
        hResidualLinearization hJLipschitz hγ_nonneg hlam_pos hc_lower
        (min_le_right _ _) hkData.1 (hBall k) hkData.2.1 hkData.2.2).1
  have hBound2 :
      ∀ k : ℕ,
        ‖x (k + 1) - xStar‖ ≤
          q * ‖x k - xStar‖ := by
    intro k
    have hkData := hInvControl (x k) (Metric.ball_subset_ball (min_le_left _ _) (hBall k))
    simpa [hx_succ k, q] using
      (next_error_bounds D r xStar lam σ α γ c ε
        hOpen hConvex hxStar hResidualC2 hJBound hStationary
        hResidualLinearization hJLipschitz hγ_nonneg hlam_pos hc_lower
        (min_le_right _ _) hkData.1 (hBall k) hkData.2.1 hkData.2.2).2
  have hTendsto : Tendsto x atTop (nhds xStar) := by
    exact tendsto_of_norm_error_contracts (le_of_lt hq_pos) hq_lt_one hBound2
  have hLinear : HasLinearConvergenceTo x xStar := by
    refine ⟨hTendsto, ?_⟩
    exact ⟨q, ⟨hq_pos, hq_lt_one⟩, hBound2⟩
  have hStrict :
      ∀ k : ℕ, x k ≠ xStar → ‖x (k + 1) - xStar‖ < ‖x k - xStar‖ := by
    intro k hk_ne
    have hkNormPos : 0 < ‖x k - xStar‖ := by
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hk_ne)
    have hqMulLt : q * ‖x k - xStar‖ < ‖x k - xStar‖ := by
      nlinarith
    exact lt_of_le_of_lt (hBound2 k) hqMulLt
  refine ⟨x, hx_zero, hD, hStep, hLinear, hBound1, ?_, hStrict⟩
  intro k
  simpa [q] using hBound2 k

/-- A convergent Gauss–Newton orbit for a twice continuously differentiable residual `r`
has Q-quadratic convergence to a zero `xStar` of `r` if the normal matrix is positive definite
near `xStar` and the least-squares Hessian and inverse normal matrix are locally Lipschitz in
the entrywise sup norm. At a zero residual, the least-squares objective attains its global
minimum and the coefficient of the linear error term vanishes. -/
theorem quadraticConvergence_of_zeroResidual
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xStar : EuclideanSpace ℝ (Fin n))
    (hResidualC2 : ContDiff ℝ 2 r)
    (hStep : ∀ k : ℕ, solvesGaussNewtonNormalEquation r (x k) (x (k + 1)))
    (hTendsto : Tendsto x atTop (nhds xStar))
    (hNormalMatrixPosDef :
      ∃ δ > 0, ∀ y : EuclideanSpace ℝ (Fin n),
        y ∈ Metric.ball xStar δ →
          (gaussNewtonNormalMatrix r y).PosDef)
    (hHessianLipschitz :
      ∃ δ > 0, ∃ L > 0, ∀ x y : EuclideanSpace ℝ (Fin n),
        x ∈ Metric.ball xStar δ →
        y ∈ Metric.ball xStar δ →
          matrixMaxEntryNorm (G[r](x) - G[r](y)) ≤ L * ‖x - y‖)
    (hInverseLipschitz :
      ∃ δ > 0, ∃ L > 0, ∀ x y : EuclideanSpace ℝ (Fin n),
        x ∈ Metric.ball xStar δ →
        y ∈ Metric.ball xStar δ →
          matrixMaxEntryNorm ((gaussNewtonNormalMatrix r x)⁻¹ - (gaussNewtonNormalMatrix r y)⁻¹) ≤
            L * ‖x - y‖)
    (hResidualZero : r xStar = 0) :
    HasQuadraticConvergenceTo x xStar := by
  rcases hNormalMatrixPosDef with ⟨δ, hδ, hNormalMatrixPosDef⟩
  have hGramPosDef : (gaussNewtonNormalMatrix r xStar).PosDef :=
    hNormalMatrixPosDef xStar <| by
      simpa [Metric.mem_ball] using hδ
  have hNormalMatrixPosDef' :
      ∃ δ > 0, ∀ y : EuclideanSpace ℝ (Fin n),
        y ∈ Metric.ball xStar δ →
          (gaussNewtonNormalMatrix r y).PosDef :=
    ⟨δ, hδ, hNormalMatrixPosDef⟩
  have hMinOn :
      IsMinOn (nonlinearLeastSquaresObjective r) Set.univ xStar :=
    nonlinearLeastSquaresObjective_isMinOn_univ_of_residual_eq_zero r xStar hResidualZero
  have hLocalMin : IsLocalMin (nonlinearLeastSquaresObjective r) xStar :=
    hMinOn.isLocalMin (by simp)
  have hLinearCoeffZero :
      gaussNewtonLinearErrorCoefficient r xStar = 0 :=
    gaussNewtonLinearErrorCoefficient_eq_zero_of_residual_eq_zero r xStar hResidualZero
  let K : ℝ := max 1 (Real.sqrt ((n * n : ℕ) : ℝ))
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hSqrt_le_K : Real.sqrt ((n * n : ℕ) : ℝ) ≤ K := le_max_right _ _
  have transferLipschitz (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
      (hEntry : ∃ δ > 0, ∃ L > 0, ∀ x y : EuclideanSpace ℝ (Fin n),
        x ∈ Metric.ball xStar δ → y ∈ Metric.ball xStar δ →
          matrixMaxEntryNorm (A x - A y) ≤ L * ‖x - y‖) :
      ∃ δ > 0, ∃ L > 0, ∀ x y : EuclideanSpace ℝ (Fin n),
        x ∈ Metric.ball xStar δ → y ∈ Metric.ball xStar δ →
          ‖A x - A y‖ ≤ L * ‖x - y‖ := by
    obtain ⟨δ, hδ, L, hL, hLip⟩ := hEntry
    refine ⟨δ, hδ, K * L, mul_pos hK hL, ?_⟩
    intro x y hx hy
    let Δ := A x - A y
    have hΔ : 0 ≤ matrixMaxEntryNorm Δ := by
      unfold matrixMaxEntryNorm
      rw [Matrix.norm_def]
      exact norm_nonneg _
    change matrixL2OperatorNorm Δ ≤ (K * L) * ‖x - y‖
    calc
      matrixL2OperatorNorm Δ ≤ Real.sqrt ((n * n : ℕ) : ℝ) * matrixMaxEntryNorm Δ :=
        matrixL2OperatorNorm_le_sqrt_mul_matrixMaxEntryNorm Δ
      _ ≤ K * matrixMaxEntryNorm Δ := mul_le_mul_of_nonneg_right hSqrt_le_K hΔ
      _ ≤ K * (L * ‖x - y‖) := mul_le_mul_of_nonneg_left (hLip x y hx hy) hK.le
      _ = (K * L) * ‖x - y‖ := (mul_assoc K L _).symm
  obtain ⟨C, _, hBound⟩ :=
    gaussNewton_errorNorm_eventually_le_linear_plus_quadratic r x xStar hResidualC2 hLocalMin hStep
      hGramPosDef hTendsto hNormalMatrixPosDef'
      (transferLipschitz (fun y ↦ G[r](y)) hHessianLipschitz)
      (transferLipschitz (fun y ↦ (gaussNewtonNormalMatrix r y)⁻¹) hInverseLipschitz)
  exact HasQuadraticConvergenceTo.ofEventuallyBound hTendsto C (by
    simpa [hLinearCoeffZero] using hBound)

/-- In a nonempty dimension, the real spectrum of a positive definite Gauss–Newton normal
matrix has a strictly positive least element. -/
private theorem exists_pos_isLeast_normalMatrixSpectrum
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n))
    (hNonempty : Nonempty (Fin n))
    (hPosDef : (gaussNewtonNormalMatrix r xStar).PosDef) :
    ∃ lam > 0, IsLeast (spectrum ℝ (gaussNewtonNormalMatrix r xStar)) lam := by
  classical
  have hRangeNonempty : (Set.range hPosDef.isHermitian.eigenvalues).Nonempty := by
    obtain ⟨i⟩ := hNonempty
    exact ⟨_, ⟨i, rfl⟩⟩
  obtain ⟨lam, hLeast⟩ :=
    (Set.finite_range hPosDef.isHermitian.eigenvalues).isCompact.exists_isLeast hRangeNonempty
  have hLamPos : 0 < lam := by
    obtain ⟨i, rfl⟩ := hLeast.1
    exact hPosDef.eigenvalues_pos i
  refine ⟨lam, hLamPos, ?_⟩
  rw [hPosDef.isHermitian.spectrum_real_eq_range_eigenvalues]
  exact hLeast

/-- Let `r` be twice continuously differentiable on an open convex domain `D`, with Jacobian
bounded by `α` and `γ`-Lipschitz in the Euclidean operator norm. If `xStar ∈ D` is a zero
of `r` with positive definite normal matrix, there is a single positive radius such that every
starting point in its ball admits a Gauss–Newton orbit that stays in `D`, solves the normal
equation at every step, and converges Q-quadratically to `xStar`. The residual-linearization
bound holds with coefficient zero. -/
theorem exists_quadraticConvergence_of_zeroResidual
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (xStar : EuclideanSpace ℝ (Fin n)) (α γ : ℝ)
    (hOpen : IsOpen D)
    (hConvex : Convex ℝ D)
    (hxStar : xStar ∈ D)
    (hResidualC2 : ContDiffOn ℝ 2 r D)
    (hJLipschitz :
      ∀ x ∈ D, ∀ y ∈ D,
        ‖(Matrix.toEuclideanLin
            (J[r](x) - J[r](y))).toContinuousLinearMap‖ ≤
          γ * ‖x - y‖)
    (hJBound :
      ∀ x : EuclideanSpace ℝ (Fin n), x ∈ D →
        ‖(Matrix.toEuclideanLin (J[r](x))).toContinuousLinearMap‖ ≤ α)
    (hGramPosDef : (gaussNewtonNormalMatrix r xStar).PosDef)
    (hResidualZero : r xStar = 0) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ x0 : EuclideanSpace ℝ (Fin n), x0 ∈ Metric.ball xStar ε →
        ∃ x : ℕ → EuclideanSpace ℝ (Fin n),
          x 0 = x0 ∧
            (∀ k : ℕ, x k ∈ D) ∧
            (∀ k : ℕ, solvesGaussNewtonNormalEquation r (x k) (x (k + 1))) ∧
            HasQuadraticConvergenceTo x xStar := by
  have hStationary : g[r](xStar) = 0 :=
    leastSquaresGradient_eq_zero_of_residual_eq_zero r xStar hResidualZero
  have hResidualLinearization :
      ∀ x : EuclideanSpace ℝ (Fin n), x ∈ D →
        ‖Matrix.toEuclideanLin
            ((J[r](x) - J[r](xStar))ᵀ) (r xStar)‖ ≤
          0 * ‖x - xStar‖ := by
    intro x hx
    simp [hResidualZero]
  by_cases hNonempty : Nonempty (Fin n)
  · obtain ⟨lam, hLamPos, hLeast⟩ :=
      exists_pos_isLeast_normalMatrixSpectrum r xStar hNonempty hGramPosDef
    obtain ⟨ε, hε, hLocal⟩ :=
      exists_linearConvergence_of_smallestEigenvalueGap
        D r xStar lam 0 α γ 2
        hOpen hConvex hxStar hResidualC2 hJLipschitz hJBound
        (by norm_num) hStationary hLeast hResidualLinearization
        (by norm_num) (by simpa using hLamPos)
    refine ⟨ε, hε, fun x0 hx0 ↦ ?_⟩
    obtain ⟨x, hxInit, hxD, hxStep, hLinear, hBound, _, _⟩ := hLocal x0 hx0
    refine ⟨x, hxInit, hxD, hxStep,
      HasQuadraticConvergenceTo.ofEventuallyBound hLinear.tendsto (2 * α * γ / (2 * lam)) ?_⟩
    exact Eventually.of_forall fun k ↦ by simpa using hBound k
  · exact ⟨1, by norm_num, fun x0 _hx0 ↦ by
      have hx0_eq : x0 = xStar := by
        ext i
        exact (hNonempty ⟨i⟩).elim
      refine ⟨fun _ : ℕ ↦ xStar, ?_, ?_, ?_, ?_⟩
      · simpa [hx0_eq]
      · exact fun _ ↦ hxStar
      · intro k
        -- In the zero-dimensional branch the orbit is constant, so the normal equation is trivial.
        rw [solvesGaussNewtonNormalEquation_iff, hStationary]
        simp
      · exact HasQuadraticConvergenceTo.ofEventuallyBound tendsto_const_nhds 0
          (Eventually.of_forall fun _ ↦ by simp)⟩

end GaussNewton

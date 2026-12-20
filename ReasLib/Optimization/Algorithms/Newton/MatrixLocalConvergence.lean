/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian.Matrix
public import ReasLib.Analysis.Convergence.QRate
public import ReasLib.Optimization.Algorithms.Newton.MatrixIteration
import ReasLib.Analysis.Calculus.FDeriv.Estimates
import ReasLib.Analysis.Matrix.EuclideanAction
import ReasLib.Analysis.Matrix.LpOperatorNorm
import ReasLib.Analysis.Matrix.NeumannSeries
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local quadratic convergence of matrix Newton iterates

Near a stationary point with a positive-definite Hessian, a locally
Lipschitz Hessian matrix field is invertible with uniformly bounded inverse
on a sufficiently small ball. Applying that inverse to the Taylor
remainder of the gradient gives a quadratic bound on the Newton error.

For a sufficiently close starting point, the recursive matrix Newton
orbit stays in the ball and converges to the stationary point at a
Q-quadratic rate.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 3.
-/

public section

noncomputable section

open Filter
open scoped Gradient Matrix.Norms.L2Operator Topology

namespace Newton

variable {n : ℕ}

/-- A locally Lipschitz Hessian matrix field that is positive definite at the center
is invertible with uniformly bounded inverse operator norm on a sufficiently small ball. -/
private theorem exists_ball_hessian_inverse_bound
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (xStar : EuclideanSpace ℝ (Fin n))
    (hHessian : HasLocalLipschitzHessianMatrixAt f G xStar)
    (hPosDef : (G xStar).PosDef) :
    ∃ ε > 0, ∃ B : ℝ, ∀ x, x ∈ Metric.ball xStar ε →
      IsUnit (G x) ∧ ‖(G x)⁻¹‖ ≤ B := by
  classical
  cases n with
  | zero =>
    refine ⟨1, by norm_num, ‖(G xStar)⁻¹‖, ?_⟩
    intro x _hx
    -- All points coincide in the zero-dimensional space.
    have hx : x = xStar := Subsingleton.elim _ _
    subst hx
    exact ⟨hPosDef.isUnit, le_rfl⟩
  | succ n =>
    rcases hHessian with ⟨ε0, hε0, _hDeriv, L, hL_nonneg, hL⟩
    let α : ℝ := ‖(G xStar)⁻¹‖
    let β : ℝ := 1 / (α + 1)
    let ε : ℝ := min ε0 (β / max L 1)
    have hε_pos : 0 < ε := by
      -- Choose a radius that is simultaneously inside the Hessian-Lipschitz ball and
      -- small enough for the von Neumann perturbation threshold.
      refine lt_min hε0 ?_
      dsimp [ε, β]
      positivity
    have hxStar : xStar ∈ Metric.ball xStar ε0 := by
      simpa [Metric.mem_ball] using hε0
    have hRootUnit : IsUnit (G xStar) := hPosDef.isUnit
    have hNormL2 :
        IsMatrixNorm (lpMatrixNorm (2 : ENNReal) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → ℝ) := by
      simpa [lpMatrixNorm] using
        (inducedMatrixNorm_isMatrixNorm
          (domainNorm := lpNorm (2 : ENNReal))
          (codomainNorm := lpNorm (2 : ENNReal)))
    have hSubL2 :
        MatrixNormSubmultiplicative
          (lpMatrixNorm (2 : ENNReal) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → ℝ) := by
      simpa using (lpMatrixNorm_isSubmultiplicative (n := n + 1) (p := (2 : ENNReal)))
    have hOneL2 :
        lpMatrixNorm (2 : ENNReal) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 1 := by
      simpa [lpMatrixNorm] using
        (inducedMatrixNorm_one (n := n + 1) (vectorNorm := lpNorm (2 : ENNReal)))
    have hRootInvLp :
        lpMatrixNorm (2 : ENNReal) (G xStar)⁻¹ ≤ α := by
      calc
        lpMatrixNorm (2 : ENNReal) (G xStar)⁻¹ = ‖(G xStar)⁻¹‖ := by
          rw [l2MatrixNorm_eq_l2OperatorNorm]
        _ ≤ α := by
          simp [α]
    have hαβ : α * β < 1 := by
      -- The chosen scalar perturbation threshold is strictly below the inverse-norm radius.
      have hα1_pos : 0 < α + 1 := by
        dsimp [α]
        positivity
      dsimp [β]
      rw [mul_one_div]
      exact (div_lt_iff₀ hα1_pos).2 (by linarith [show (0 : ℝ) ≤ α by simp [α]])
    refine ⟨ε, hε_pos, α / (1 - α * β), ?_⟩
    intro x hx
    have hε_le_root : ε ≤ ε0 := by
      dsimp [ε]
      exact min_le_left _ _
    have hε_le_small : ε ≤ β / max L 1 := by
      dsimp [ε]
      exact min_le_right _ _
    have hx0 : x ∈ Metric.ball xStar ε0 := by
      have hxε : dist x xStar < ε := by
        simpa [Metric.mem_ball] using hx
      exact by
        simpa [Metric.mem_ball] using lt_of_lt_of_le hxε hε_le_root
    have hpert : ‖G xStar - G x‖ ≤ β := by
      have hxnorm : ‖x - xStar‖ < ε := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hxnorm_le : ‖x - xStar‖ ≤ ε := le_of_lt hxnorm
      have hsmall :
          max L 1 * (β / max L 1) = β := by
        have hmax_ne : max L 1 ≠ 0 := by
          positivity
        field_simp [β, hmax_ne]
      calc
        ‖G xStar - G x‖ = ‖G x - G xStar‖ := by
          rw [norm_sub_rev]
        _ ≤ L * ‖x - xStar‖ := hL x xStar hx0 hxStar
        _ ≤ L * ε := mul_le_mul_of_nonneg_left hxnorm_le hL_nonneg
        _ ≤ L * (β / max L 1) := mul_le_mul_of_nonneg_left hε_le_small hL_nonneg
        _ ≤ max L 1 * (β / max L 1) := by
          refine mul_le_mul_of_nonneg_right (le_max_left _ _) ?_
          positivity
        _ = β := hsmall
    have hpert_lp :
        lpMatrixNorm (2 : ENNReal) (G xStar - G x) ≤ β := by
      rw [l2MatrixNorm_eq_l2OperatorNorm]
      exact hpert
    have hneumann :=
      Matrix.isUnit_and_matrixNorm_inv_le_of_sub_le
        (N := lpMatrixNorm (2 : ENNReal))
        hNormL2 hSubL2 hOneL2
        (A := G xStar) (B := G x)
        (α := α) (β := β)
        hRootUnit hRootInvLp hpert_lp hαβ
    refine ⟨hneumann.1, ?_⟩
    have hbound_lp :
        lpMatrixNorm (2 : ENNReal) (G x)⁻¹ ≤ α / (1 - α * β) := hneumann.2
    rw [l2MatrixNorm_eq_l2OperatorNorm] at hbound_lp
    exact hbound_lp

/-- At a stationary center, the Newton update error is the inverse Hessian applied to
the first-order Taylor remainder of the gradient at the current iterate. -/
private theorem matrixUpdateError_eq_inverseRemainder
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (xStar xk xNext : EuclideanSpace ℝ (Fin n))
    (hCritical : gradient f xStar = 0)
    (hGk : IsUnit (G xk))
    (hNext :
      xNext = xk - Matrix.toEuclideanLin ((G xk)⁻¹) (gradient f xk)) :
    xNext - xStar =
      Matrix.toEuclideanLin ((G xk)⁻¹)
        (gradient f xStar - gradient f xk -
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (G xk))
            (xStar - xk)) := by
  subst xNext
  have hcancel :
      Matrix.toEuclideanLin ((G xk)⁻¹)
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (G xk)
          (xk - xStar)) =
        xk - xStar := by
    -- Reuse the dedicated cancellation bridge instead of reopening coordinate algebra here.
    simpa using
      Matrix.toEuclideanLin_inv_toEuclideanCLM_apply (G xk) hGk (xk - xStar)
  calc
    xk - Matrix.toEuclideanLin ((G xk)⁻¹) (gradient f xk) - xStar
        = (xk - xStar) - Matrix.toEuclideanLin ((G xk)⁻¹) (gradient f xk) := by
            abel_nf
    _ = Matrix.toEuclideanLin ((G xk)⁻¹)
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (G xk)
            (xk - xStar)) -
          Matrix.toEuclideanLin ((G xk)⁻¹) (gradient f xk) := by
            rw [hcancel]
    _ = Matrix.toEuclideanLin ((G xk)⁻¹)
          ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (G xk)
            (xk - xStar)) - gradient f xk) := by
            exact
              ((Matrix.toEuclideanLin ((G xk)⁻¹)).map_sub
                (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (G xk)
                  (xk - xStar))
                (gradient f xk)).symm
    _ = Matrix.toEuclideanLin ((G xk)⁻¹)
          (gradient f xStar - gradient f xk -
            (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (G xk))
              (xStar - xk)) := by
            have hflip :
                (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (G xk))
                    (xk - xStar) =
                  -(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (G xk))
                    (xStar - xk) := by
              simp [sub_eq_add_neg, map_add, map_neg]
            rw [hflip]
            simp [hCritical, sub_eq_add_neg, add_left_comm, add_comm]

/-- Near a stationary point with a positive-definite Hessian and a locally Lipschitz
Hessian matrix field, the field is invertible and the Newton update error is bounded
by a uniform nonnegative multiple of the square of the current error. -/
theorem exists_ball_matrixUpdate_quadratic_bound
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (xStar : EuclideanSpace ℝ (Fin n))
    (hHessian : HasLocalLipschitzHessianMatrixAt f G xStar)
    (hCritical : gradient f xStar = 0)
    (hPosDef : (G xStar).PosDef) :
    ∃ ε > 0, ∃ C : ℝ, 0 ≤ C ∧
      (∀ x : EuclideanSpace ℝ (Fin n), x ∈ Metric.ball xStar ε → IsUnit (G x)) ∧
      ∀ ⦃xk xNext : EuclideanSpace ℝ (Fin n)⦄,
        xk ∈ Metric.ball xStar ε →
        IsUnit (G xk) →
        xNext = xk - Matrix.toEuclideanLin ((G xk)⁻¹) (gradient f xk) →
        ‖xNext - xStar‖ ≤ C * ‖xk - xStar‖ ^ (2 : ℕ) := by
  rcases HasLocalLipschitzHessianMatrixAt.exists_ball_fderiv f G xStar hHessian with
    ⟨εDeriv, hεDeriv, γ, hDiff, hFDeriv, hLip⟩
  rcases exists_ball_hessian_inverse_bound f G xStar hHessian hPosDef with
    ⟨εInv, hεInv, B, hInvBound⟩
  let ε : ℝ := min εDeriv εInv
  let C : ℝ := B * ((γ : ℝ) / 2)
  have hε : 0 < ε := by
    -- Work on the intersection of the derivative-Lipschitz ball and the inverse-control ball.
    exact lt_min hεDeriv hεInv
  have hxStarBall : xStar ∈ Metric.ball xStar ε := by
    change xStar ∈ Metric.ball xStar (min εDeriv εInv)
    exact Metric.mem_ball_self hε
  have hB_nonneg : 0 ≤ B := by
    -- Evaluate the inverse bound at `xStar` to record that the uniform constant is nonnegative.
    have hroot := (hInvBound xStar (Metric.ball_subset_ball (min_le_right _ _) hxStarBall)).2
    linarith [norm_nonneg ((G xStar)⁻¹)]
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨ε, hε, C, hC_nonneg, ?_, ?_⟩
  · intro x hx
    exact (hInvBound x (Metric.ball_subset_ball (min_le_right _ _) hx)).1
  intro xk xNext hxk hGk hNext
  have hxkDeriv : xk ∈ Metric.ball xStar εDeriv :=
    Metric.ball_subset_ball (min_le_left _ _) hxk
  have hxkInv : xk ∈ Metric.ball xStar εInv :=
    Metric.ball_subset_ball (min_le_right _ _) hxk
  have hxStarDeriv : xStar ∈ Metric.ball xStar εDeriv :=
    Metric.ball_subset_ball (min_le_left _ _) hxStarBall
  have hxStarEq : xk + (xStar - xk) = xStar := by
    abel_nf
  have hxd : xk + (xStar - xk) ∈ Metric.ball xStar εDeriv := by
    simpa [hxStarEq] using hxStarDeriv
  have hTaylor :=
    norm_sub_sub_fderiv_add_le_of_lipschitzOnWith
      (Metric.ball xStar εDeriv)
      (gradient f)
      xk
      (xStar - xk)
      γ
      Metric.isOpen_ball
      (convex_ball xStar εDeriv)
      hxkDeriv
      hDiff
      hLip
      hxd
  have hRemainder :
      ‖gradient f xStar - gradient f xk -
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (G xk))
            (xStar - xk)‖ ≤
        ((γ : ℝ) / 2) * ‖xStar - xk‖ ^ (2 : ℕ) := by
    -- Keep the Taylor remainder in the CLM normal form already used by the Newton update bridge.
    simpa [hxStarEq, hFDeriv xk hxkDeriv] using hTaylor
  have hInvNorm : ‖(G xk)⁻¹‖ ≤ B := (hInvBound xk hxkInv).2
  calc
    ‖xNext - xStar‖
        = ‖Matrix.toEuclideanLin ((G xk)⁻¹)
            (gradient f xStar - gradient f xk -
              (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (G xk))
                (xStar - xk))‖ := by
            rw [matrixUpdateError_eq_inverseRemainder f G xStar xk xNext hCritical hGk hNext]
    _ = ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) ((G xk)⁻¹))
          (gradient f xStar - gradient f xk -
            (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (G xk))
              (xStar - xk))‖ := by
            rfl
    _ ≤ ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) ((G xk)⁻¹))‖ *
          ‖gradient f xStar - gradient f xk -
            (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (G xk))
              (xStar - xk)‖ := by
            exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖(G xk)⁻¹‖ *
          ‖gradient f xStar - gradient f xk -
            (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (G xk))
              (xStar - xk)‖ := by
            rw [Matrix.l2_opNorm_toEuclideanCLM]
    _ ≤ B * (((γ : ℝ) / 2) * ‖xStar - xk‖ ^ (2 : ℕ)) := by
            exact mul_le_mul hInvNorm hRemainder (norm_nonneg _) hB_nonneg
    _ = C * ‖xk - xStar‖ ^ (2 : ℕ) := by
          have hnorm_rev : ‖xStar - xk‖ = ‖xk - xStar‖ := by
            rw [norm_sub_rev]
          rw [hnorm_rev]
          simp [C, mul_assoc]

/-- A quadratic Newton step bound implies small-ball invariance and a linear contraction
when the quadratic constant times the small radius is at most one. -/
private theorem matrixSequence_smallBall_contraction
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    {ε C δ q : ℝ}
    (hδ_pos : 0 < δ)
    (hδ_lt_ε : δ < ε)
    (hC_nonneg : 0 ≤ C)
    (hq_def : q = C * δ)
    (hq_le_one : q ≤ 1)
    (hStep :
      ∀ ⦃xk xNext : EuclideanSpace ℝ (Fin n)⦄,
        xk ∈ Metric.ball xStar ε →
        IsUnit (G xk) →
        xNext = xk - Matrix.toEuclideanLin ((G xk)⁻¹) (gradient f xk) →
        ‖xNext - xStar‖ ≤ C * ‖xk - xStar‖ ^ (2 : ℕ))
    {x0 : EuclideanSpace ℝ (Fin n)}
    {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx0 : ‖x0 - xStar‖ < δ)
    (hSeq : IsMatrixSequence f x s (fun k ↦ G (x k)) x0) :
    ∀ k : ℕ,
      ‖x k - xStar‖ ≤ δ ∧
        ‖x (k + 1) - xStar‖ ≤ q * ‖x k - xStar‖ := by
  have hq_nonneg : 0 ≤ q := by
    rw [hq_def]
    exact mul_nonneg hC_nonneg (le_of_lt hδ_pos)
  intro k
  induction k with
  | zero =>
      have hx0le : ‖x 0 - xStar‖ ≤ δ := by
        simpa [hSeq.stepSpec.1] using le_of_lt hx0
      have hx0Ball : x 0 ∈ Metric.ball xStar ε := by
        -- The initial iterate lies in the working ball because `δ < ε`.
        simpa [Metric.mem_ball, dist_eq_norm] using lt_of_le_of_lt hx0le hδ_lt_ε
      have hquad := hStep hx0Ball (hSeq.isUnit 0) (hSeq.nextEq_sub_inv_gradient 0)
      have hsq :
          ‖x 0 - xStar‖ ^ (2 : ℕ) ≤ δ * ‖x 0 - xStar‖ := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right hx0le (norm_nonneg _)
      have hcontract0 : ‖x 1 - xStar‖ ≤ q * ‖x 0 - xStar‖ := by
        calc
          ‖x 1 - xStar‖ ≤ C * ‖x 0 - xStar‖ ^ (2 : ℕ) := hquad
          _ ≤ C * (δ * ‖x 0 - xStar‖) := by
                exact mul_le_mul_of_nonneg_left hsq hC_nonneg
          _ = q * ‖x 0 - xStar‖ := by
                calc
                  C * (δ * ‖x 0 - xStar‖) = (C * δ) * ‖x 0 - xStar‖ := by ring
                  _ = q * ‖x 0 - xStar‖ := by rw [← hq_def]
      exact ⟨hx0le, hcontract0⟩
  | succ k hk =>
      have hk1le : ‖x (k + 1) - xStar‖ ≤ δ := by
        -- The inductive contraction keeps the next iterate inside the same small ball.
        calc
          ‖x (k + 1) - xStar‖ ≤ q * ‖x k - xStar‖ := hk.2
          _ ≤ q * δ := by
                exact mul_le_mul_of_nonneg_left hk.1 hq_nonneg
          _ ≤ 1 * δ := by
                exact mul_le_mul_of_nonneg_right hq_le_one (le_of_lt hδ_pos)
          _ = δ := by ring
      have hk1Ball : x (k + 1) ∈ Metric.ball xStar ε := by
        simpa [Metric.mem_ball, dist_eq_norm] using lt_of_le_of_lt hk1le hδ_lt_ε
      have hquad :=
        hStep hk1Ball (hSeq.isUnit (k + 1)) (hSeq.nextEq_sub_inv_gradient (k + 1))
      have hsq :
          ‖x (k + 1) - xStar‖ ^ (2 : ℕ) ≤ δ * ‖x (k + 1) - xStar‖ := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right hk1le (norm_nonneg _)
      have hcontractSucc :
          ‖x (k + 2) - xStar‖ ≤ q * ‖x (k + 1) - xStar‖ := by
        calc
          ‖x (k + 2) - xStar‖ ≤ C * ‖x (k + 1) - xStar‖ ^ (2 : ℕ) := hquad
          _ ≤ C * (δ * ‖x (k + 1) - xStar‖) := by
                exact mul_le_mul_of_nonneg_left hsq hC_nonneg
          _ = q * ‖x (k + 1) - xStar‖ := by
                calc
                  C * (δ * ‖x (k + 1) - xStar‖) =
                      (C * δ) * ‖x (k + 1) - xStar‖ := by ring
                  _ = q * ‖x (k + 1) - xStar‖ := by rw [← hq_def]
      exact ⟨hk1le, hcontractSucc⟩

/-- The quadratic step bound keeps the recursive orbit in the small ball, where every
supplied stage matrix is invertible. -/
private theorem matrixIterates_smallBall_isUnit
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    {ε C δ q : ℝ}
    (hδ_pos : 0 < δ)
    (hδ_lt_ε : δ < ε)
    (hC_nonneg : 0 ≤ C)
    (hq_def : q = C * δ)
    (hq_le_one : q ≤ 1)
    (hInv :
      ∀ x : EuclideanSpace ℝ (Fin n), x ∈ Metric.ball xStar ε → IsUnit (G x))
    (hStep :
      ∀ ⦃xk xNext : EuclideanSpace ℝ (Fin n)⦄,
        xk ∈ Metric.ball xStar ε →
        IsUnit (G xk) →
        xNext = xk - Matrix.toEuclideanLin ((G xk)⁻¹) (gradient f xk) →
        ‖xNext - xStar‖ ≤ C * ‖xk - xStar‖ ^ (2 : ℕ))
    {x0 : EuclideanSpace ℝ (Fin n)}
    (hx0 : ‖x0 - xStar‖ < δ) :
    ∀ k : ℕ,
      ‖matrixIterates f G x0 k - xStar‖ ≤ δ ∧
        IsUnit (G (matrixIterates f G x0 k)) := by
  have hq_nonneg : 0 ≤ q := by
    rw [hq_def]
    exact mul_nonneg hC_nonneg (le_of_lt hδ_pos)
  intro k
  induction k with
  | zero =>
      have hx0le : ‖matrixIterates f G x0 0 - xStar‖ ≤ δ := by
        simpa [matrixIterates_zero] using le_of_lt hx0
      have hx0Ball : x0 ∈ Metric.ball xStar ε := by
        -- The recursive orbit starts inside the common working ball.
        simpa [Metric.mem_ball, dist_eq_norm] using lt_of_le_of_lt
          (show ‖x0 - xStar‖ ≤ δ by exact le_of_lt hx0) hδ_lt_ε
      simpa [matrixIterates_zero] using And.intro hx0le (hInv x0 hx0Ball)
  | succ k hk =>
      have hxkBall : matrixIterates f G x0 k ∈ Metric.ball xStar ε := by
        simpa [Metric.mem_ball, dist_eq_norm] using lt_of_le_of_lt hk.1 hδ_lt_ε
      have hquad :=
        hStep hxkBall hk.2 (matrixIterates_succ f G x0 k)
      have hsq :
          ‖matrixIterates f G x0 k - xStar‖ ^ (2 : ℕ) ≤
            δ * ‖matrixIterates f G x0 k - xStar‖ := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right hk.1 (norm_nonneg _)
      have hcontract :
          ‖matrixIterates f G x0 (k + 1) - xStar‖ ≤
            q * ‖matrixIterates f G x0 k - xStar‖ := by
        calc
          ‖matrixIterates f G x0 (k + 1) - xStar‖ ≤
              C * ‖matrixIterates f G x0 k - xStar‖ ^ (2 : ℕ) := hquad
          _ ≤ C * (δ * ‖matrixIterates f G x0 k - xStar‖) := by
                exact mul_le_mul_of_nonneg_left hsq hC_nonneg
          _ = q * ‖matrixIterates f G x0 k - xStar‖ := by
                calc
                  C * (δ * ‖matrixIterates f G x0 k - xStar‖) =
                      (C * δ) * ‖matrixIterates f G x0 k - xStar‖ := by ring
                  _ = q * ‖matrixIterates f G x0 k - xStar‖ := by rw [← hq_def]
      have hk1le : ‖matrixIterates f G x0 (k + 1) - xStar‖ ≤ δ := by
        calc
          ‖matrixIterates f G x0 (k + 1) - xStar‖ ≤
              q * ‖matrixIterates f G x0 k - xStar‖ := hcontract
          _ ≤ q * δ := by
                exact mul_le_mul_of_nonneg_left hk.1 hq_nonneg
          _ ≤ 1 * δ := by
                exact mul_le_mul_of_nonneg_right hq_le_one (le_of_lt hδ_pos)
          _ = δ := by ring
      have hxk1Ball : matrixIterates f G x0 (k + 1) ∈ Metric.ball xStar ε := by
        simpa [Metric.mem_ball, dist_eq_norm] using lt_of_le_of_lt hk1le hδ_lt_ε
      exact ⟨hk1le, hInv _ hxk1Ball⟩

/-- For a stationary point with a positive-definite Hessian and a locally Lipschitz
Hessian matrix field, every sufficiently close start admits a full-step Newton sequence. -/
theorem exists_matrixSequence_of_posDef
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (xStar : EuclideanSpace ℝ (Fin n))
    (hHessian : HasLocalLipschitzHessianMatrixAt f G xStar)
    (hCritical : gradient f xStar = 0)
    (hPosDef : (G xStar).PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x0 : EuclideanSpace ℝ (Fin n), ‖x0 - xStar‖ < δ →
      ∃ x s : ℕ → EuclideanSpace ℝ (Fin n),
        IsMatrixSequence f x s (fun k ↦ G (x k)) x0 := by
  rcases exists_ball_matrixUpdate_quadratic_bound f G xStar hHessian hCritical hPosDef with
    ⟨ε, hε, C, hC_nonneg, hUnit, hStep⟩
  let δ : ℝ := min (ε / 2) (1 / (C + 1))
  let q : ℝ := C * δ
  have hδ_pos : 0 < δ := by
    -- Shrink the working ball until the quadratic estimate implies self-mapping.
    have hε_half_pos : 0 < ε / 2 := by positivity
    have hC1_pos : 0 < C + 1 := by linarith
    have hInv_pos : 0 < 1 / (C + 1) := by positivity
    exact lt_min hε_half_pos hInv_pos
  have hδ_lt_ε : δ < ε := by
    have hhalf_lt : ε / 2 < ε := by nlinarith
    exact lt_of_le_of_lt (min_le_left _ _) hhalf_lt
  have hq_le_one : q ≤ 1 := by
    have hδ_le_inv : δ ≤ 1 / (C + 1) := min_le_right _ _
    have hmul :
        q ≤ C * (1 / (C + 1)) := by
      dsimp [q]
      exact mul_le_mul_of_nonneg_left hδ_le_inv hC_nonneg
    have hfrac :
        C * (1 / (C + 1)) ≤ 1 := by
      have hC1_pos : 0 < C + 1 := by linarith
      rw [mul_one_div]
      exact (div_le_iff₀ hC1_pos).2 (by linarith)
    exact le_trans hmul hfrac
  refine ⟨δ, hδ_pos, ?_⟩
  intro x0 hx0
  have hUnitOrbit :=
    matrixIterates_smallBall_isUnit
      (hδ_pos := hδ_pos)
      (hδ_lt_ε := hδ_lt_ε)
      (hC_nonneg := hC_nonneg)
      (hq_def := rfl)
      (hq_le_one := hq_le_one)
      (hInv := hUnit)
      (hStep := hStep)
      hx0
  -- Use the primitive-recursive Newton orbit and the canonical Newton directions.
  refine ⟨matrixIterates f G x0, fun k ↦ matrixDirection f (matrixIterates f G x0 k) G, ?_⟩
  exact matrixIterates_isMatrixSequence_of_isUnit f G x0 (fun k ↦ (hUnitOrbit k).2)

/-- Every full-step Newton sequence started sufficiently close to a stationary point
with a positive-definite Hessian and a locally Lipschitz Hessian matrix field converges to it. -/
theorem matrixSequence_tendsto_of_posDef
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (xStar : EuclideanSpace ℝ (Fin n))
    (hHessian : HasLocalLipschitzHessianMatrixAt f G xStar)
    (hCritical : gradient f xStar = 0)
    (hPosDef : (G xStar).PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x0 : EuclideanSpace ℝ (Fin n), ‖x0 - xStar‖ < δ →
      ∀ x s : ℕ → EuclideanSpace ℝ (Fin n),
        IsMatrixSequence f x s (fun k ↦ G (x k)) x0 →
        Tendsto x atTop (𝓝 xStar) := by
  rcases exists_ball_matrixUpdate_quadratic_bound f G xStar hHessian hCritical hPosDef with
    ⟨ε, hε, C, hC_nonneg, _hUnit, hStep⟩
  let δ : ℝ := min (ε / 2) (1 / (C + 1))
  let q : ℝ := C * δ
  have hδ_pos : 0 < δ := by
    -- The same small radius ensures both ball invariance and a contraction factor below `1`.
    have hε_half_pos : 0 < ε / 2 := by positivity
    have hC1_pos : 0 < C + 1 := by linarith
    have hInv_pos : 0 < 1 / (C + 1) := by positivity
    exact lt_min hε_half_pos hInv_pos
  have hδ_lt_ε : δ < ε := by
    have hhalf_lt : ε / 2 < ε := by nlinarith
    exact lt_of_le_of_lt (min_le_left _ _) hhalf_lt
  have hq_lt_one : q < 1 := by
    have hδ_le_inv : δ ≤ 1 / (C + 1) := min_le_right _ _
    have hmul :
        q ≤ C * (1 / (C + 1)) := by
      dsimp [q]
      exact mul_le_mul_of_nonneg_left hδ_le_inv hC_nonneg
    have hfrac :
        C * (1 / (C + 1)) < 1 := by
      have hC1_pos : 0 < C + 1 := by linarith
      rw [mul_one_div]
      exact (div_lt_iff₀ hC1_pos).2 (by linarith)
    exact lt_of_le_of_lt hmul hfrac
  have hq_le_one : q ≤ 1 := le_of_lt hq_lt_one
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    exact mul_nonneg hC_nonneg (le_of_lt hδ_pos)
  refine ⟨δ, hδ_pos, ?_⟩
  intro x0 hx0 x s hSeq
  have hsmall :=
    matrixSequence_smallBall_contraction
      (hδ_pos := hδ_pos)
      (hδ_lt_ε := hδ_lt_ε)
      (hC_nonneg := hC_nonneg)
      (hq_def := rfl)
      (hq_le_one := hq_le_one)
      (hStep := hStep)
      hx0
      hSeq
  -- Convert the one-step contraction produced by the small-ball induction into convergence.
  exact tendsto_of_norm_error_contracts hq_nonneg hq_lt_one (fun k ↦ (hsmall k).2)

/-- Every full-step Newton sequence started sufficiently close to a stationary point
with a positive-definite Hessian and a locally Lipschitz Hessian matrix field converges
Q-quadratically to that point. -/
theorem matrixSequence_quadratic_of_posDef
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (xStar : EuclideanSpace ℝ (Fin n))
    (hHessian : HasLocalLipschitzHessianMatrixAt f G xStar)
    (hCritical : gradient f xStar = 0)
    (hPosDef : (G xStar).PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x0 : EuclideanSpace ℝ (Fin n), ‖x0 - xStar‖ < δ →
      ∀ x s : ℕ → EuclideanSpace ℝ (Fin n),
        IsMatrixSequence f x s (fun k ↦ G (x k)) x0 →
        HasQuadraticConvergenceTo x xStar := by
  rcases matrixSequence_tendsto_of_posDef
      f G xStar hHessian hCritical hPosDef with
    ⟨δConv, hδConv, hConv⟩
  rcases exists_ball_matrixUpdate_quadratic_bound f G xStar hHessian hCritical hPosDef with
    ⟨ε, hε, C, hC_nonneg, _hUnit, hStep⟩
  let δQuad : ℝ := min (ε / 2) (1 / (C + 1))
  let q : ℝ := C * δQuad
  let δ : ℝ := min δConv δQuad
  have hδQuad_pos : 0 < δQuad := by
    -- Reuse the same local radius as in the convergence proof for the quadratic recurrence.
    have hε_half_pos : 0 < ε / 2 := by positivity
    have hC1_pos : 0 < C + 1 := by linarith
    have hInv_pos : 0 < 1 / (C + 1) := by positivity
    exact lt_min hε_half_pos hInv_pos
  have hδQuad_lt_ε : δQuad < ε := by
    have hhalf_lt : ε / 2 < ε := by nlinarith
    exact lt_of_le_of_lt (min_le_left _ _) hhalf_lt
  have hq_lt_one : q < 1 := by
    have hδ_le_inv : δQuad ≤ 1 / (C + 1) := min_le_right _ _
    have hmul :
        q ≤ C * (1 / (C + 1)) := by
      dsimp [q]
      exact mul_le_mul_of_nonneg_left hδ_le_inv hC_nonneg
    have hfrac :
        C * (1 / (C + 1)) < 1 := by
      have hC1_pos : 0 < C + 1 := by linarith
      rw [mul_one_div]
      exact (div_lt_iff₀ hC1_pos).2 (by linarith)
    exact lt_of_le_of_lt hmul hfrac
  have hδ_pos : 0 < δ := by
    exact lt_min hδConv hδQuad_pos
  have hq_le_one : q ≤ 1 := le_of_lt hq_lt_one
  refine ⟨δ, hδ_pos, ?_⟩
  intro x0 hx0 x s hSeq
  have hx0Conv : ‖x0 - xStar‖ < δConv := lt_of_lt_of_le hx0 (min_le_left _ _)
  have hx0Quad : ‖x0 - xStar‖ < δQuad := lt_of_lt_of_le hx0 (min_le_right _ _)
  have hTendsto := hConv x0 hx0Conv x s hSeq
  have hsmall :=
    matrixSequence_smallBall_contraction
      (hδ_pos := hδQuad_pos)
      (hδ_lt_ε := hδQuad_lt_ε)
      (hC_nonneg := hC_nonneg)
      (hq_def := rfl)
      (hq_le_one := hq_le_one)
      (hStep := hStep)
      hx0Quad
      hSeq
  have hBound :
      ∀ k : ℕ, ‖x (k + 1) - xStar‖ ≤ C * ‖x k - xStar‖ ^ (2 : ℕ) := by
    intro k
    have hxkBall : x k ∈ Metric.ball xStar ε := by
      -- The small-ball induction feeds the one-step quadratic estimate at every iterate.
      simpa [Metric.mem_ball, dist_eq_norm] using
        lt_of_le_of_lt (hsmall k).1 hδQuad_lt_ε
    exact hStep hxkBall (hSeq.isUnit k) (hSeq.nextEq_sub_inv_gradient k)
  exact HasQuadraticConvergenceTo.ofEventuallyBound hTendsto C
    (Filter.Eventually.of_forall hBound)

end Newton

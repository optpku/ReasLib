/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.EuclideanAction
public import ReasLib.Analysis.Normed.Normalize
public import ReasLib.Optimization.Algorithms.TrustRegion.LeastSquares
public import ReasLib.Optimization.LeastSquares.NormalEquation
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Order.Field

/-!
# Limits of Levenberg–Marquardt steps as damping varies

For a fixed full-column-rank Jacobian and residual, the damped step tends to
the undamped Gauss–Newton step as positive damping tends to zero. As damping
tends to infinity, multiplying the step by the damping parameter gives a
vector tending to the negative normal-equation gradient. For a nonzero
gradient the normalized steps therefore approach the unit steepest-descent
direction. For a zero gradient the positive-damping steps are zero.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 7.
-/

public section

open Filter Matrix NormedSpace

namespace LevenbergMarquardt

variable {m n : ℕ}

/-- For a full-column-rank Jacobian and nonnegative damping, a residual-driven
Levenberg–Marquardt step is the negative inverse regularized Gram action on the gradient.
Full rank ensures invertibility also at zero damping. -/
theorem step_eq_neg_inv_of_nonneg
    (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m))
    (step : EuclideanSpace ℝ (Fin n))
    (hfullRank : Function.Injective J.toEuclideanLin)
    {μ : ℝ} (hμ : 0 ≤ μ)
    (hstep : solvesLevenbergMarquardtNormalEquation
      J (trustRegionLevenbergMarquardtGradient J r).ofLp μ step.ofLp) :
    step = -((Jᵀ * J + μ • 1)⁻¹).toEuclideanLin
      (trustRegionLevenbergMarquardtGradient J r) := by
  have hA : IsUnit (Jᵀ * J + μ • 1) := by
    rcases eq_or_lt_of_le hμ with rfl | hμ'
    · simpa using (J.posDef_transpose_mul_self_of_injective hfullRank).isUnit
    · exact (Matrix.posDef_transpose_mul_self_add_smul_one J μ hμ').isUnit
  exact Matrix.eq_neg_inv_toEuclideanLin_of_mulVec_eq _ _ step hA hstep

private theorem smul_step_eq_neg_inv_of_solves
    (J : Matrix (Fin m) (Fin n) ℝ) (g step : EuclideanSpace ℝ (Fin n))
    {μ : ℝ} (hμ : 0 < μ)
    (hstep : solvesLevenbergMarquardtNormalEquation J g.ofLp μ step.ofLp) :
    μ • step = -((μ⁻¹ • (Jᵀ * J) + 1)⁻¹).toEuclideanLin g := by
  have hreg := Matrix.posDef_transpose_mul_self_add_smul_one J μ hμ
  have hscale : μ⁻¹ • (Jᵀ * J + μ • 1) = μ⁻¹ • (Jᵀ * J) + 1 := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]
  have hB : IsUnit (μ⁻¹ • (Jᵀ * J) + 1) := by
    rw [← hscale]
    exact (hreg.smul (inv_pos.mpr hμ)).isUnit
  apply Matrix.eq_neg_inv_toEuclideanLin_of_mulVec_eq _ g (μ • step) hB
  rw [← hscale, WithLp.ofLp_smul, Matrix.smul_mulVec, Matrix.mulVec_smul,
    smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]
  exact hstep

/-- With positive damping, scaling a residual-driven Levenberg–Marquardt step by `μ`
gives the negative inverse action of `μ⁻¹ • (Jᵀ * J) + 1` on the least-squares gradient. -/
theorem smul_step_eq_neg_inv
    (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m))
    (step : EuclideanSpace ℝ (Fin n)) {μ : ℝ} (hμ : 0 < μ)
    (hstep : solvesLevenbergMarquardtNormalEquation
      J (trustRegionLevenbergMarquardtGradient J r).ofLp μ step.ofLp) :
    μ • step = -((μ⁻¹ • (Jᵀ * J) + 1)⁻¹).toEuclideanLin
      (trustRegionLevenbergMarquardtGradient J r) :=
  smul_step_eq_neg_inv_of_solves J _ step hμ hstep

private theorem continuousAt_neg_inv_action
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (hA : ContinuousAt A t) (hdet : (A t).det ≠ 0) :
    ContinuousAt (fun x ↦ -((A x)⁻¹).toEuclideanLin g) t := by
  have hinv : ContinuousAt (fun x ↦ (A x)⁻¹) t :=
    (continuousAt_matrix_inv (A t) (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet)).comp hA
  have hmul : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ -(M.mulVec g.ofLp)) :=
    (Continuous.matrix_mulVec continuous_id continuous_const).neg
  have hcoord := hmul.continuousAt.comp hinv
  have hLp := (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin n ↦ ℝ)).continuousAt.comp hcoord
  simpa only [Function.comp_def, WithLp.toLp_neg, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    using hLp

/-- For a fixed residual and a full-column-rank Jacobian, Levenberg–Marquardt
steps solving the normal equation at every nonnegative damping value converge to
the undamped Gauss–Newton step `s 0` as damping tends to zero through positive values. -/
theorem tendsto_step_nhdsWithin_zero
    (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m))
    (s : ℝ → EuclideanSpace ℝ (Fin n))
    (hfullRank : Function.Injective J.toEuclideanLin)
    (h_step : ∀ ⦃μ : ℝ⦄, 0 ≤ μ → solvesLevenbergMarquardtNormalEquation
      J (trustRegionLevenbergMarquardtGradient J r).ofLp μ (s μ).ofLp) :
    Tendsto s (nhdsWithin 0 (Set.Ioi (0 : ℝ))) (nhds (s 0)) := by
  let A : ℝ → Matrix (Fin n) (Fin n) ℝ := fun μ ↦ Jᵀ * J + μ • 1
  let g := trustRegionLevenbergMarquardtGradient J r
  have hs0 : s 0 = -((A 0)⁻¹).toEuclideanLin g :=
    step_eq_neg_inv_of_nonneg J r (s 0) hfullRank le_rfl (h_step le_rfl)
  have hA : Continuous A := continuous_const.add (continuous_id.smul continuous_const)
  have hdet : (A 0).det ≠ 0 := by
    simpa [A] using ((Matrix.isUnit_iff_isUnit_det _).mp
      (J.posDef_transpose_mul_self_of_injective hfullRank).isUnit).ne_zero
  have hlim := (continuousAt_neg_inv_action A g hA.continuousAt hdet).tendsto
  have heq : (fun μ ↦ -((A μ)⁻¹).toEuclideanLin g) =ᶠ[nhdsWithin 0 (Set.Ioi (0 : ℝ))] s := by
    filter_upwards [eventually_mem_nhdsWithin] with μ hμ
    have hμ' : 0 ≤ μ := le_of_lt (Set.mem_Ioi.mp hμ)
    exact (step_eq_neg_inv_of_nonneg J r (s μ) hfullRank hμ' (h_step hμ')).symm
  rw [hs0]
  exact (hlim.mono_left nhdsWithin_le_nhds).congr' heq

/-- For a fixed real Jacobian and right-hand side `g`, solutions of the normal
equation at positive damping satisfy `μ • s μ → -g` as damping tends to positive infinity. -/
theorem tendsto_smul_step_atTop
    (J : Matrix (Fin m) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n))
    (s : ℝ → EuclideanSpace ℝ (Fin n))
    (h_step : ∀ ⦃μ : ℝ⦄, 0 < μ →
      solvesLevenbergMarquardtNormalEquation J g.ofLp μ (s μ).ofLp) :
    Tendsto (fun μ ↦ μ • s μ) atTop (nhds (-g)) := by
  let B : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ t • (Jᵀ * J) + 1
  have hB : Continuous B := (continuous_id.smul continuous_const).add continuous_const
  have hdet : (B 0).det ≠ 0 := by simp [B]
  have hbase : Tendsto (fun t ↦ -((B t)⁻¹).toEuclideanLin g) (nhds 0) (nhds (-g)) := by
    simpa [B, Matrix.toEuclideanLin] using
      (continuousAt_neg_inv_action B g hB.continuousAt hdet).tendsto
  apply (hbase.comp (tendsto_inv_atTop_zero : Tendsto (fun μ : ℝ ↦ μ⁻¹) atTop (nhds 0))).congr'
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with μ hμ
  exact (smul_step_eq_neg_inv_of_solves J g (s μ) hμ (h_step hμ)).symm

/-- For a fixed Jacobian and residual, normalized Levenberg–Marquardt steps solving
the normal equation at every positive damping value converge to the normalized
steepest-descent direction as damping tends to positive infinity. When the gradient
vanishes, the steps at positive damping and the limiting direction are zero. -/
theorem tendsto_normalize_step_atTop
    (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m))
    (s : ℝ → EuclideanSpace ℝ (Fin n))
    (h_step : ∀ ⦃μ : ℝ⦄, 0 < μ → solvesLevenbergMarquardtNormalEquation
      J (trustRegionLevenbergMarquardtGradient J r).ofLp μ (s μ).ofLp) :
    Tendsto (fun μ ↦ normalize (s μ)) atTop
      (nhds (normalize (-trustRegionLevenbergMarquardtGradient J r))) := by
  let g := trustRegionLevenbergMarquardtGradient J r
  change Tendsto (fun μ ↦ normalize (s μ)) atTop (nhds (normalize (-g)))
  by_cases hg : g = 0
  · simp only [hg, neg_zero, normalize_zero_eq_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with μ hμ
    have hs : s μ = 0 := by
      simpa [hg] using step_eq_neg_inv_mulVec_of_solves J g (s μ) hμ (h_step hμ)
    simp [hs]
  · have hlim := (tendsto_smul_step_atTop J g s h_step).normalize_of_ne_zero (neg_ne_zero.mpr hg)
    apply hlim.congr'
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with μ hμ
    exact normalize_smul_of_pos hμ (s μ)

end LevenbergMarquardt

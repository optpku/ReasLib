/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.InexactNewton.ModelResidual
public import ReasLib.Optimization.LeastSquares.NormalEquation
public import ReasLib.Analysis.Calculus.LeastSquares.Derivatives
public import ReasLib.Analysis.Matrix.OperatorNorm
public import ReasLib.Analysis.MetricSpace.LocalDifference
import ReasLib.Analysis.Matrix.EuclideanAction
import ReasLib.Analysis.Calculus.FDeriv.Estimates
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stopping criteria for inexact Gauss–Newton steps

The normal-equation residual is evaluated at the computed step. The
superlinear criterion only needs consistency at the limit. For quadratic
convergence it suffices that the residual vanishes there or that the
objective Hessian varies at most linearly from its value there.

## References

* W. Sun and Y. Yuan, *Optimization Theory and Methods*, Chapter 7, Exercise 4.
-/

public section

noncomputable section

open Filter Matrix Asymptotics Topology
open scoped LeastSquares Matrix.Norms.L2Operator

namespace GaussNewton

variable {m n : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "clm" => (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))

variable (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))

/-- The unregularized normal-equation residual for the actual step
from `y` to `yNext`. -/
@[expose] def stepResidual (y yNext : V) : V :=
  g[r](y) + Matrix.toEuclideanLin (gaussNewtonNormalMatrix r y) (yNext - y)

/-- Zero residual is the exact Gauss–Newton normal equation. -/
theorem stepResidual_eq_zero_iff (y yNext : V) :
    stepResidual r y yNext = 0 ↔ solvesGaussNewtonNormalEquation r y yNext := by
  rw [stepResidual, add_comm, add_eq_zero_iff_eq_neg, solvesGaussNewtonNormalEquation_iff]

/-- Evaluation in residual coordinates gives `Jᵀ(r + Js)`. -/
theorem stepResidual_eq (y yNext : V) :
    stepResidual r y yNext =
      Matrix.toEuclideanLin (J[r](y))ᵀ (r y + Matrix.toEuclideanLin (J[r](y)) (yNext-y)) := by
  unfold stepResidual
  rw [gaussNewtonNormalMatrix_eq, map_add, Matrix.toEuclideanLin_mul_apply]
  rfl

private theorem gram (y : V) :
    clm (gaussNewtonNormalMatrix r y) =
      (fderiv ℝ r y).adjoint.comp (fderiv ℝ r y) := by
  have hj : Matrix.toEuclideanLin (J[r](y)) = (fderiv ℝ r y).toLinearMap :=
    LinearMap.ext fun v => residualJacobianMatrix_apply_eq_fderiv r y v
  have ht := Matrix.conjTranspose_mul_self_toEuclideanLin (J[r](y))
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hj, ContinuousLinearMap.adjoint_toLinearMap]
    at ht
  exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun ht v

variable {r} {x : ℕ → EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin n)}

private theorem smooth_gram (hc : ContDiffAt ℝ 2 r z) :
    ContDiffAt ℝ 1 (fun y => clm (gaussNewtonNormalMatrix r y)) z := by
  simp_rw [gram]
  have hd : ContDiffAt ℝ 1 (fderiv ℝ r) z := by simpa using hc.fderiv_right_succ
  have ha : ContDiffAt ℝ 1 (fun y => (fderiv ℝ r y).adjoint) z :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := V)
      (F := EuclideanSpace ℝ (Fin m))).toLinearIsometry.toContinuousLinearMap.contDiff.contDiffAt.comp z hd
  exact ha.clm_comp hd

/-- At a stationary point with vanishing correction, the normal matrices
and the gradient form a consistent model with invertible limit. -/
theorem regular (hc : ContDiffAt ℝ 2 r z) (hx : Tendsto x atTop (𝓝 z))
    (hg : g[r](z) = 0) (hp : (G[r](z)).PosDef) (hs : S[r](z) = 0) :
    IsRegularLinearModel x z (fun k => g[r](x k))
      (fun k => clm (gaussNewtonNormalMatrix r (x k)))
      (clm (G[r](z))) := by
  refine ⟨hx, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := clm (G[r](z))⁻¹)
    · change clm (G[r](z)) * clm (G[r](z))⁻¹ = 1
      rw [← map_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit), map_one]
    · change clm (G[r](z))⁻¹ * clm (G[r](z)) = 1
      rw [← map_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit), map_one]
  · rw [leastSquaresHessianMatrix, hs, add_zero]
    exact (smooth_gram hc).continuousAt.tendsto.comp hx
  · have h := (hasFDerivAt_leastSquaresGradient r z hc).isLittleO.comp_tendsto hx
    simpa only [Function.comp_def, hg, sub_zero] using h

/-- Relative accuracy tending to zero is necessary and sufficient for
superlinear convergence. No exact step is required. -/
theorem superlinear_iff (hc : ContDiffAt ℝ 2 r z) (hx : Tendsto x atTop (𝓝 z))
    (hg : g[r](z) = 0) (hp : (G[r](z)).PosDef) (hs : S[r](z) = 0) :
    HasSuperlinearConvergenceTo x z ↔
      (fun k => stepResidual r (x k) (x (k+1))) =o[atTop] fun k => g[r](x k) :=
  (regular hc hx hg hp hs).superlinear_iff

/-- Along the given sequence a second-order approximation of the gradient
at the limit suffices. No uniform estimate in a neighborhood is needed. -/
theorem quadratic_iff_of_gradient_remainder
    (hc : ContDiffAt ℝ 2 r z) (hx : Tendsto x atTop (𝓝 z))
    (hg : g[r](z) = 0) (hp : (G[r](z)).PosDef) (hs : S[r](z) = 0)
    (ht : (fun k => g[r](x k) - clm (G[r](z)) (x k - z)) =O[atTop]
      fun k => ‖x k - z‖^2) :
    HasQuadraticConvergenceTo x z ↔
      (fun k => stepResidual r (x k) (x (k+1))) =O[atTop] fun k => ‖g[r](x k)‖^2 := by
  apply (regular hc hx hg hp hs).quadratic_iff
  let A := fun y => clm (gaussNewtonNormalMatrix r y)
  have he : clm (G[r](z)) = A z := by rw [leastSquaresHessianMatrix, hs, add_zero]; rfl
  rw [he] at ht
  obtain ⟨K,T,hT,hK⟩ := (smooth_gram hc).exists_lipschitzOnWith
  have hdiff : (fun k => (A (x k) - A z) (x k - z)) =O[atTop] fun k => ‖x k - z‖^2 := by
    apply IsBigO.of_bound (K : ℝ)
    filter_upwards [hx.eventually hT] with k hk
    have hb : ‖A (x k) - A z‖ ≤ (K : ℝ) * ‖x k - z‖ :=
      lipschitzOnWith_iff_norm_sub_le.mp hK hk (mem_of_mem_nhds hT)
    simpa only [Real.norm_eq_abs, abs_pow, abs_norm, abs_mul, sq, mul_assoc] using
      ((A (x k) - A z).le_opNorm (x k - z)).trans
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  apply (ht.sub hdiff).congr_left
  intro k
  simp only [_root_.sub_apply, sub_sub_sub_cancel_right, A]

private theorem smooth_near (hc : ContDiffAt ℝ 2 r z) :
    ∃ δ > 0, ∀ y ∈ Metric.ball z δ, ContDiffAt ℝ 2 r y := by
  obtain ⟨s,hs,hcs⟩ := hc.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hs
  exact ⟨δ,hδ,fun y hy => hcs.contDiffAt
    (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy) hsub)⟩

/-- The Hessian bound is measured from the limit point only. A pairwise
Lipschitz condition, global smoothness, and bounded level sets are unnecessary. -/
theorem quadratic_iff_of_hessian
    (hc : ContDiffAt ℝ 2 r z) (hx : Tendsto x atTop (𝓝 z))
    (hg : g[r](z) = 0) (hp : (G[r](z)).PosDef) (hs : S[r](z) = 0)
    (hl : LocalDifferenceEstimateAt (fun y => G[r](y)) z) :
    HasQuadraticConvergenceTo x z ↔
      (fun k => stepResidual r (x k) (x (k+1))) =O[atTop] fun k => ‖g[r](x k)‖^2 := by
  apply quadratic_iff_of_gradient_remainder hc hx hg hp hs
  obtain ⟨δ,C,hC⟩ := hl
  obtain ⟨a,ha,hsmooth⟩ := smooth_near hc
  apply IsBigO.of_bound C.1
  filter_upwards [hx.eventually (Metric.ball_mem_nhds z δ.2),
    hx.eventually (Metric.ball_mem_nhds z ha)] with k hk hk'
  have hseg := (convex_ball z a).segment_subset (Metric.mem_ball_self ha) hk'
  have hh := norm_firstOrderRemainder_le_of_holderDerivative
    (f := fun y => g[r](y)) (x := z) (y := x k) C.2.le (β := 1) zero_le_one
    (fun y hy => (hasFDerivAt_leastSquaresGradient r y (hsmooth y (hseg hy))).differentiableAt)
    (by
      intro y hy
      rw [(hasFDerivAt_leastSquaresGradient r y (hsmooth y (hseg hy))).fderiv,
        (hasFDerivAt_leastSquaresGradient r z hc).fderiv, ← map_sub, Real.rpow_one]
      have hb := hC y ((convex_ball z δ.1).segment_subset (Metric.mem_ball_self δ.2) hk hy)
      rw [Matrix.l2_opNorm_def] at hb
      exact hb)
  rw [hg, sub_zero, (hasFDerivAt_leastSquaresGradient r z hc).fderiv,
    show (1:ℝ)+1 = 2 by norm_num, Real.rpow_two] at hh
  simpa only [Real.norm_eq_abs, abs_pow, abs_norm] using hh

/-- At a zero residual the residual map itself supplies the required
quadratic remainder. Its second derivatives only need to be continuous. -/
theorem quadratic_iff_of_zero
    (hc : ContDiffAt ℝ 2 r z) (hx : Tendsto x atTop (𝓝 z))
    (hz : r z = 0) (hp : (G[r](z)).PosDef) :
    HasQuadraticConvergenceTo x z ↔
      (fun k => stepResidual r (x k) (x (k+1))) =O[atTop] fun k => ‖g[r](x k)‖^2 := by
  have hg : g[r](z) = 0 := by simp [leastSquaresGradient, hz]
  have hs : S[r](z) = 0 := by simp [leastSquaresCorrectionMatrix, hz]
  apply (regular hc hx hg hp hs).quadratic_iff
  have hd : ContDiffAt ℝ 1 (fderiv ℝ r) z := by simpa using hc.fderiv_right_succ
  obtain ⟨K,T,hT,hK⟩ := hd.exists_lipschitzOnWith
  obtain ⟨a,ha,hsmooth⟩ := smooth_near hc
  obtain ⟨b,hb,hsub⟩ := Metric.mem_nhds_iff.mp hT
  let B := ‖fderiv ℝ r z‖ + 1
  have hB : ‖fderiv ℝ r z‖ < B := lt_add_one _
  have hbound : ∀ᶠ k in atTop, ‖fderiv ℝ r (x k)‖ < B :=
    (hd.continuousAt.tendsto.comp hx).norm.eventually (gt_mem_nhds hB)
  let δ := min a b
  have hδ : 0 < δ := lt_min ha hb
  have ht : Metric.ball z δ ⊆ T :=
    Set.Subset.trans (Metric.ball_subset_ball (min_le_right _ _)) hsub
  apply IsBigO.of_bound (B * ((K : ℝ)/2))
  filter_upwards [hx.eventually (Metric.ball_mem_nhds z hδ),hbound] with k hk hbk
  have hrem := norm_sub_sub_fderiv_le_of_lipschitzOnWith r K (Metric.ball z δ) (x k) z
    (fun y hy => (hsmooth y (Metric.ball_subset_ball (min_le_left _ _) hy)).differentiableAt
      (by norm_num)) (hK.mono ht) ((convex_ball z δ).segment_subset hk (Metric.mem_ball_self hδ))
  rw [hz, zero_sub, norm_sub_rev z, ← neg_sub (x k) z, map_neg, sub_neg_eq_add,
    neg_add_eq_sub, norm_sub_rev] at hrem
  rw [leastSquaresGradient_eq_fderivAdjoint_apply, gram, ContinuousLinearMap.comp_apply,
    ← map_sub, Real.norm_eq_abs, abs_pow, abs_norm, mul_assoc]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_mul hbk.le hrem (norm_nonneg _) ((norm_nonneg _).trans hbk.le)

end GaussNewton

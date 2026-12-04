/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Problems.ConvexComposite.FirstOrder
public import ReasLib.Analysis.Normed.LocalMin
import ReasLib.Optimization.Problems.ConvexComposite.ModelDecrease
import ReasLib.Analysis.Convex.Lipschitz
import ReasLib.Analysis.Normed.Normalize
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict local minima of convex-composite objectives

For a convex outer function composed with a continuously differentiable map
between Euclidean spaces, positivity of the first-order model in every nonzero
direction implies a strict local minimum. Compactness gives a uniform lower bound
for the model on the unit sphere. A convex secant inequality and local Lipschitz
control of the outer function then give strict increase for all sufficiently
small positive steps in unit directions.
-/

public section

open scoped Topology

namespace ReasLib.ConvexComposite

variable {n m : ℕ}

/-- If the first-order model at `xStar` is positive in every nonzero direction,
it has a uniform positive lower bound on the unit sphere. -/
theorem exists_pos_le_firstOrderModel_on_unitSphere
    [Nontrivial (EuclideanSpace ℝ (Fin n))]
    (problem : ConvexComposite (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))
    (xStar : EuclideanSpace ℝ (Fin n))
    (h_positive : ∀ d : EuclideanSpace ℝ (Fin n), d ≠ 0 → 0 < problem.firstOrderModel xStar d) :
    ∃ δ > 0, ∀ d ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      δ ≤ problem.firstOrderModel xStar d := by
  refine (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_forall_le'
    (problem.continuous_firstOrderModel xStar).continuousOn ?_
  intro d hd
  exact h_positive d (ne_zero_of_mem_unit_sphere ⟨d, hd⟩)

/-- For every nonnegative step size `α`, `α` times the first-order model is a lower bound
for the increment of the convex outer function along the affine approximation to the
inner map. -/
theorem firstOrderModel_smul_le_secant
    (problem : ConvexComposite (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))
    (xStar d : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 ≤ α) :
    α * problem.firstOrderModel xStar d ≤
      problem.outerFunction
          (problem.smoothMap xStar + α • ((fderiv ℝ problem.smoothMap xStar) d)) -
        problem.objective xStar := by
  have hchi :=
    compositeNonsmoothChi_le_neg_compositeNonsmoothDF
      problem.outerFunction problem.smoothMap xStar (α • d) problem.outerFunction_convex
  rw [compositeNonsmoothChi_ray_eq_sub_fderiv_smul,
    compositeNonsmoothDF_smul_nonneg
      problem.outerFunction problem.smoothMap xStar d problem.outerFunction_convex hα] at hchi
  simpa only [firstOrderModel_eq_compositeNonsmoothDF, objective_apply, neg_neg, neg_sub]
    using neg_le_neg hchi

/-- If the first-order model at `xStar` is positive in every nonzero direction,
there is one radius within which every positive step in a unit direction strictly
increases the composite objective. -/
theorem exists_strictIncrease_on_unitSphere
    [Nontrivial (EuclideanSpace ℝ (Fin n))]
    (problem : ConvexComposite (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))
    (xStar : EuclideanSpace ℝ (Fin n))
    (h_positive :
      ∀ d : EuclideanSpace ℝ (Fin n), d ≠ 0 →
        0 < problem.firstOrderModel xStar d) :
    ∃ ε > 0,
      ∀ d : EuclideanSpace ℝ (Fin n), d ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
        ∀ {α : ℝ}, 0 < α → α < ε → problem.objective xStar < problem.objective (xStar + α • d) := by
  obtain ⟨δ, hδpos, hδle⟩ := problem.exists_pos_le_firstOrderModel_on_unitSphere xStar h_positive
  have h_outer_local :
      LocallyLipschitzAt problem.outerFunction (problem.smoothMap xStar) :=
    convexOn_univ_locallyLipschitzAt
      problem.outerFunction (problem.smoothMap xStar) problem.outerFunction_convex
  rcases locallyLipschitzAt_iff.mp h_outer_local with ⟨ρ, hρ, K, hK⟩
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) := fderiv ℝ problem.smoothMap xStar
  let L : ℝ := max (K : ℝ) 1
  let M : ℝ := max ‖A‖ 1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right (K : ℝ) 1)
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right ‖A‖ 1)
  have hKleL : (K : ℝ) ≤ L := le_max_left (K : ℝ) 1
  have hdiff : DifferentiableAt ℝ problem.smoothMap xStar :=
    problem.smoothMap_contDiff.contDiffAt.differentiableAt
      (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hA : HasFDerivAt problem.smoothMap A xStar := by
    simpa [A] using hdiff.hasFDerivAt
  have hremainderEvent :
      ∀ᶠ y in nhds xStar,
        ‖problem.smoothMap y - problem.smoothMap xStar - A (y - xStar)‖ ≤
          (δ / (2 * L)) * ‖y - xStar‖ := by
    simpa [A] using hA.isLittleO.bound (show 0 < δ / (2 * L) by positivity)
  rcases Metric.eventually_nhds_iff_ball.mp hremainderEvent with ⟨εrem, hεrem, hremainder⟩
  have hcontSmooth : ContinuousAt problem.smoothMap xStar :=
    problem.smoothMap_contDiff.contDiffAt.continuousAt
  have himageSet :
      {y : EuclideanSpace ℝ (Fin n) | problem.smoothMap y ∈ Metric.ball (problem.smoothMap xStar) (ρ / 2)} ∈
        nhds xStar := by
    simpa [Set.preimage] using
      (hcontSmooth (Metric.ball_mem_nhds (problem.smoothMap xStar) (by positivity)) :
        problem.smoothMap ⁻¹' Metric.ball (problem.smoothMap xStar) (ρ / 2) ∈ nhds xStar)
  rcases Metric.eventually_nhds_iff_ball.mp himageSet with ⟨εimg, hεimg, himage⟩
  let ε : ℝ := min εrem (min εimg (ρ / (2 * M)))
  have hεpos : 0 < ε := by
    dsimp [ε]
    refine lt_min hεrem ?_
    refine lt_min hεimg ?_
    positivity
  refine ⟨ε, hεpos, ?_⟩
  intro d hd α hαpos hαlt
  have hd_norm : ‖d‖ = 1 := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hd
  have hαlt_rem : α < εrem := by
    exact lt_of_lt_of_le hαlt (min_le_left _ _)
  have hαlt_rest : α < min εimg (ρ / (2 * M)) := by
    exact lt_of_lt_of_le hαlt (min_le_right _ _)
  have hαlt_img : α < εimg := by
    exact lt_of_lt_of_le hαlt_rest (min_le_left _ _)
  have hαlt_lin : α < ρ / (2 * M) := by
    exact lt_of_lt_of_le hαlt_rest (min_le_right _ _)
  have hy_sub : xStar + α • d - xStar = α • d := by
    abel
  have hy_ball : xStar + α • d ∈ Metric.ball xStar εimg := by
    -- The step length equals `α` because `d` is a unit vector.
    rw [Metric.mem_ball, dist_eq_norm, hy_sub]
    simpa [norm_smul, hd_norm, Real.norm_of_nonneg hαpos.le] using hαlt_img
  have hactual_ball :
      problem.smoothMap (xStar + α • d) ∈ Metric.ball (problem.smoothMap xStar) (ρ / 2) :=
    himage _ hy_ball
  have hactual_closed :
      problem.smoothMap (xStar + α • d) ∈ Metric.closedBall (problem.smoothMap xStar) ρ := by
    rw [Metric.mem_closedBall, dist_eq_norm] at ⊢
    rw [Metric.mem_ball, dist_eq_norm] at hactual_ball
    linarith
  have hlin_bound :
      ‖α • A d‖ ≤ ρ / 2 := by
    have hAd : ‖A d‖ ≤ ‖A‖ * ‖d‖ := A.le_opNorm d
    have hαMlt : α * M < ρ / 2 := by
      have htmp : α * M < (ρ / (2 * M)) * M :=
        mul_lt_mul_of_pos_right hαlt_lin hMpos
      have hMne : M ≠ 0 := ne_of_gt hMpos
      calc
        α * M < (ρ / (2 * M)) * M := htmp
        _ = ρ / 2 := by
              field_simp [hMne]
    calc
      ‖α • A d‖ = α * ‖A d‖ := by
        rw [norm_smul, Real.norm_of_nonneg hαpos.le]
      _ ≤ α * (‖A‖ * ‖d‖) := by
        gcongr
      _ = α * ‖A‖ := by rw [hd_norm, mul_one]
      _ ≤ α * M := by
        gcongr
        exact le_max_left ‖A‖ 1
      _ ≤ ρ / 2 := le_of_lt hαMlt
  have hmodel_closed :
      problem.smoothMap xStar + α • A d ∈ Metric.closedBall (problem.smoothMap xStar) ρ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hmodel_sub :
        problem.smoothMap xStar + α • A d - problem.smoothMap xStar = α • A d := by
      abel
    rw [hmodel_sub]
    linarith
  have hremainder_step :
      ‖problem.smoothMap (xStar + α • d) -
            (problem.smoothMap xStar + α • A d)‖ ≤
        (δ / (2 * L)) * α := by
    -- Evaluate the Fréchet remainder bound on the small step `xStar + α • d`.
    have hy_ball_rem : xStar + α • d ∈ Metric.ball xStar εrem := by
      rw [Metric.mem_ball, dist_eq_norm, hy_sub]
      simpa [norm_smul, hd_norm, Real.norm_of_nonneg hαpos.le] using hαlt_rem
    have hrem := hremainder _ hy_ball_rem
    have hrew :
        problem.smoothMap (xStar + α • d) -
            (problem.smoothMap xStar + α • A d) =
          problem.smoothMap (xStar + α • d) - problem.smoothMap xStar -
            A ((xStar + α • d) - xStar) := by
      rw [hy_sub, map_smul]
      abel
    calc
      ‖problem.smoothMap (xStar + α • d) -
            (problem.smoothMap xStar + α • A d)‖
        =
          ‖problem.smoothMap (xStar + α • d) - problem.smoothMap xStar -
              A ((xStar + α • d) - xStar)‖ := by
            rw [hrew]
      _ ≤ (δ / (2 * L)) * ‖(xStar + α • d) - xStar‖ := hrem
      _ = (δ / (2 * L)) * α := by
            rw [hy_sub, norm_smul, hd_norm, Real.norm_of_nonneg hαpos.le, mul_one]
  have herror_abs :
      |problem.objective (xStar + α • d) -
          problem.outerFunction (problem.smoothMap xStar + α • A d)| ≤
        (K : ℝ) *
          dist (problem.smoothMap (xStar + α • d))
            (problem.smoothMap xStar + α • A d) := by
    -- The outer function is Lipschitz on the chosen closed ball containing both comparison
    -- points.
    simpa only [Real.dist_eq, objective_apply] using
      hK.dist_le_mul
        (problem.smoothMap (xStar + α • d)) hactual_closed
        (problem.smoothMap xStar + α • A d) hmodel_closed
  have herror_lower :
      -((δ / 2) * α) ≤
        problem.objective (xStar + α • d) -
          problem.outerFunction (problem.smoothMap xStar + α • A d) := by
    have herror_lower' :
        -((K : ℝ) *
            dist (problem.smoothMap (xStar + α • d))
              (problem.smoothMap xStar + α • A d)) ≤
          problem.objective (xStar + α • d) -
            problem.outerFunction (problem.smoothMap xStar + α • A d) :=
      (abs_le.mp herror_abs).1
    have herror_upper' :
        (K : ℝ) *
            dist (problem.smoothMap (xStar + α • d))
              (problem.smoothMap xStar + α • A d) ≤
          (δ / 2) * α := by
      have hLne : L ≠ 0 := ne_of_gt hLpos
      have hcancel : L * (δ / (2 * L)) = δ / 2 := by
        field_simp [hLne]
      calc
        (K : ℝ) *
            dist (problem.smoothMap (xStar + α • d))
              (problem.smoothMap xStar + α • A d)
          ≤ L *
              dist (problem.smoothMap (xStar + α • d))
                (problem.smoothMap xStar + α • A d) := by
                gcongr
        _ = L *
              ‖problem.smoothMap (xStar + α • d) -
                  (problem.smoothMap xStar + α • A d)‖ := by
              simp [dist_eq_norm]
        _ ≤ L * ((δ / (2 * L)) * α) := by
              gcongr
        _ = (L * (δ / (2 * L))) * α := by ring
        _ = (δ / 2) * α := by rw [hcancel]
    linarith
  have hmodel_lower :
      α * δ ≤
        problem.outerFunction (problem.smoothMap xStar + α • A d) - problem.objective xStar := by
    calc
      α * δ ≤ α * problem.firstOrderModel xStar d :=
        mul_le_mul_of_nonneg_left (hδle d hd) hαpos.le
      _ ≤ _ := problem.firstOrderModel_smul_le_secant xStar d hαpos.le
  have htotal :
      (δ / 2) * α ≤ problem.objective (xStar + α • d) - problem.objective xStar := by
    linarith
  have htotal_pos : 0 < problem.objective (xStar + α • d) - problem.objective xStar := by
    have : 0 < (δ / 2) * α := by positivity
    linarith
  linarith

/-- If the first-order model at `xStar` is positive in every nonzero direction,
then `xStar` is a strict local minimizer of the composite objective. -/
theorem isStrictLocalMin_of_pos_firstOrderModel
    (problem : ConvexComposite (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))
    (xStar : EuclideanSpace ℝ (Fin n))
    (h_positive : ∀ d : EuclideanSpace ℝ (Fin n), d ≠ 0 → 0 < problem.firstOrderModel xStar d) :
    IsStrictLocalMin problem.objective xStar := by
  refine (isStrictLocalMin_iff_exists_forall_norm_sub_lt problem.objective xStar).2 ?_
  by_cases h : ∃ y : EuclideanSpace ℝ (Fin n), y ≠ xStar
  · obtain ⟨y, hy⟩ := h
    obtain ⟨ε, hε, hstep⟩ :=
      @exists_strictIncrease_on_unitSphere n m (nontrivial_of_ne y xStar hy)
        problem xStar h_positive
    refine ⟨ε, hε, ?_⟩
    intro x hx hnorm
    have hxsub_ne : x - xStar ≠ 0 := sub_ne_zero.mpr hx
    have hdSphere := NormedSpace.normalize_mem_unitSphere hxsub_ne
    have hstrict := hstep _ hdSphere (norm_pos_iff.mpr hxsub_ne) hnorm
    have hxrepr : xStar + ‖x - xStar‖ • NormedSpace.normalize (x - xStar) = x := by
      rw [NormedSpace.norm_smul_normalize]
      abel
    simpa only [hxrepr] using hstrict
  · exact ⟨1, zero_lt_one, fun x hx _ ↦ (h ⟨x, hx⟩).elim⟩

end ReasLib.ConvexComposite

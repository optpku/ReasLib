/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Measure.Haar.Radial
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.SobolevSpace.Witnesses
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.SobolevSpace.Approximation
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.Poincare
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.SobolevPoincare
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Integral.Average


noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace EuclideanMorrey
variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)


def meanLebesgueOnBall (B : Set E) (u : E → ℝ) : ℝ :=
  ⨍ z in B, u z ∂(volume : Measure E)

omit [NeZero d] in
@[deprecated_arg hR _hR (since := "2026-12-15")]
theorem riesz_kernel_integrable_of_gt_neg_dim
    {α : ℝ} (hα : -(d : ℝ) < α) {R : ℝ} (_hR : 0 < R) :
    IntegrableOn (fun x : E => ‖x‖ ^ α) (Metric.ball (0 : E) R) volume := by
  have hp : -(Module.finrank ℝ E : ℝ) < α := by rwa [finrank_euclideanSpace_fin]
  exact ((locallyIntegrable_norm_rpow hp).integrableOn_isCompact
    (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall

@[deprecated_arg hR _hR (since := "2026-12-15")]
theorem representation_formula_smooth_translated
    {x₀ : E} {R : ℝ} (_hR : 0 < R)
    {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    {x : E} (hx : x ∈ Metric.ball x₀ R) :
    ‖u x - ⨍ y in Metric.ball x₀ R, u y ∂volume‖ ≤
      (2 : ℝ) ^ d / ((d : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal) *
        ∫ y in Metric.ball x₀ R, ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume := by
  simpa only [finrank_euclideanSpace_fin, Measure.real] using
    (hu.of_le (m := 1) (by simp)).norm_sub_setAverage_ball_le_riesz volume hx

theorem integral_norm_sub_rpow_ball_at_other_center
    {α : ℝ} (hα : -(d : ℝ) < α) {z x : E} {R : ℝ} (hR : 0 < R) :
    ∫ y in Metric.ball z R, ‖x - y‖ ^ α ∂volume ≤
      (d : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal *
        (R + dist x z) ^ ((d : ℝ) + α) / ((d : ℝ) + α) := by
  have hp : -(Module.finrank ℝ E : ℝ) < α := by rwa [finrank_euclideanSpace_fin]
  have h := volume.integral_norm_sub_rpow_ball_le hp (by positivity : 0 < R + dist x z)
    (x := x) (z := z) (R := R) (Metric.ball_subset_ball' (by rw [dist_comm]))
  simpa only [finrank_euclideanSpace_fin, Measure.real] using h

omit [NeZero d] in
lemma measurable_norm_sub_rpow (α : ℝ) (x : E) :
    AEStronglyMeasurable (fun y : E => ‖x - y‖ ^ α) (volume : Measure E) := by
  exact (show Measurable (fun y : E => ‖x - y‖ ^ α) by fun_prop).aestronglyMeasurable

@[deprecated_arg hR _hR (since := "2026-12-15")]
theorem riesz_kernel_memLp
    {p : ℝ} (hp : (d : ℝ) < p) {z : E} {R : ℝ} (_hR : 0 < R) (x : E) :
    MemLp (fun y : E => ‖x - y‖ ^ (1 - (d : ℝ)))
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Metric.ball z R)) := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le (n := d)
  have hp1 : 0 < p - 1 := by linarith
  refine volume.memLp_norm_sub_rpow_ball (div_pos (by linarith) hp1) ?_ x z R
  rw [finrank_euclideanSpace_fin, ← mul_div_assoc, lt_div_iff₀ hp1]
  nlinarith

end EuclideanMorrey
end Sobolev
end Analysis
end DifferentialGeometry

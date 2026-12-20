/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Calculus.Derivative.AlmostEverywhereLipschitz
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

namespace DifferentialGeometry
namespace Analysis

open Filter Function MeasureTheory Set
open scoped Interval Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fderiv_translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (c y : E) (hg : DifferentiableAt ℝ g (y + c)) :
    fderiv ℝ (fun z : E => g (z + c)) y = fderiv ℝ g (y + c) := by
  simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
    (hg.hasFDerivAt.comp y ((hasFDerivAt_id y).add_const c)).fderiv

theorem fderiv_fderiv_translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (hg : ContDiff ℝ 2 g) (c y : E) :
    fderiv ℝ (fderiv ℝ (fun z : E => g (z + c))) y = fderiv ℝ (fderiv ℝ g) (y + c) := by
  have h : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by decide)
  rw [show fderiv ℝ (fun z : E => g (z + c)) = fun z => fderiv ℝ g (z + c) from
    funext fun z => fderiv_translate g c z (hg.differentiable (by decide) _)]
  exact fderiv_translate _ c y (h.differentiable one_ne_zero _)

theorem second_order_taylor_isLittleO_of_hasFDerivWithinAt_fderiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {L : NNReal} {f : E → F} {s : Set E} {x : E}
    (hs : s ∈ 𝓝 x) (hf : LipschitzOnWith L f s)
    {B : E →L[ℝ] E →L[ℝ] F}
    (hD : HasFDerivWithinAt (fderiv ℝ f) B {y | DifferentiableAt ℝ f y} x) :
    (fun y => f y - f x - fderiv ℝ f x (y - x) - (1 / 2 : ℝ) • B (y - x) (y - x))
      =o[𝓝 x] (fun y => ‖y - x‖ ^ 2) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  have hbound := hD.isLittleO.bound (half_pos hc)
  obtain ⟨r, hr, hrb⟩ := Metric.mem_nhdsWithin_iff.mp hbound
  obtain ⟨R, hR, hRs⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [Metric.ball_mem_nhds x (half_pos (lt_min hr hR))] with y hy
  by_cases hxy : y = x
  · subst y
    simp
  have hn : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hsmall : 2 * ‖y - x‖ < min r R := by
    have hh : ‖y - x‖ < min r R / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hy
    linarith
  have hbs : Metric.ball x (2 * ‖y - x‖) ⊆ s := by
    intro z hz
    exact hRs (lt_trans hz (hsmall.trans_le (min_le_right r R)))
  have hLip := hf.mono hbs
  have hdiff : ∀ᵐ z ∂μ.restrict (Metric.ball x (2 * ‖y - x‖)), DifferentiableAt ℝ f z := by
    filter_upwards [hLip.ae_differentiableWithinAt Metric.isOpen_ball.measurableSet,
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz hzb
    exact hz.differentiableAt (Metric.isOpen_ball.mem_nhds hzb)
  have hest : ∀ᵐ z ∂μ.restrict (Metric.ball x (2 * ‖y - x‖)),
      ‖fderiv ℝ f z - (fderiv ℝ f x - B x) - B z‖ ≤ c * ‖y - x‖ := by
    filter_upwards [hdiff, ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hzd hzb
    have hzr : z ∈ Metric.ball x r := lt_trans hzb (hsmall.trans_le (min_le_left r R))
    have h := hrb ⟨hzr, hzd⟩
    have heq : fderiv ℝ f z - (fderiv ℝ f x - B x) - B z =
        fderiv ℝ f z - fderiv ℝ f x - B (z - x) := by rw [map_sub]; abel
    rw [heq]
    calc
      _ ≤ c / 2 * ‖z - x‖ := h
      _ ≤ c / 2 * (2 * ‖y - x‖) :=
        mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp hzb).le) (by positivity)
      _ = c * ‖y - x‖ := by ring
  have hh := norm_sub_quadratic_le_of_ae_norm_fderiv_sub_le Metric.isOpen_ball (convex_ball _ _)
    hLip (fderiv ℝ f x - B x) B (C := ⟨c * ‖y - x‖, by positivity⟩) hest
    (Metric.mem_ball_self (by positivity : 0 < 2 * ‖y - x‖))
    (show y ∈ Metric.ball x (2 * ‖y - x‖) by rw [Metric.mem_ball, dist_eq_norm]; linarith)
  have heq : f y - f x - (fderiv ℝ f x - B x) (y - x) - B x (y - x) =
      f y - f x - fderiv ℝ f x (y - x) := by rw [sub_apply]; abel
  rw [heq] at hh
  change ‖f y - f x - fderiv ℝ f x (y - x) - (1 / 2 : ℝ) • B (y - x) (y - x)‖ ≤
    (c * ‖y - x‖) * ‖y - x‖ at hh
  change ‖f y - f x - fderiv ℝ f x (y - x) - (1 / 2 : ℝ) • B (y - x) (y - x)‖ ≤
    c * ‖‖y - x‖ ^ 2‖
  rw [Real.norm_of_nonneg (sq_nonneg ‖y - x‖)]
  nlinarith only [hh]

theorem fderiv_fderiv_comp_affine
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} (A : E →L[ℝ] F) (c : F) (y v w : E)
    (hf : ContDiffAt ℝ 2 f (c + A y)) :
    fderiv ℝ (fderiv ℝ (fun z => f (c + A z))) y v w =
      fderiv ℝ (fderiv ℝ f) (c + A y) (A v) (A w) := by
  have hg (z : E) : HasFDerivAt (fun q => c + A q) A z := A.hasFDerivAt.const_add c
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) (c + A y) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have heq : fderiv ℝ (fun z => f (c + A z)) =ᶠ[𝓝 y]
      (fun z => (fderiv ℝ f (c + A z)).comp A) := by
    filter_upwards [(hg y).continuousAt (hf.eventually (by norm_num))] with z hz
    change ContDiffAt ℝ 2 f (c + A z) at hz
    exact ((hz.differentiableAt (by norm_num)).hasFDerivAt.comp z (hg z)).fderiv
  rw [heq.fderiv_eq]
  have hdcomp : DifferentiableAt ℝ (fun z => fderiv ℝ f (c + A z)) y :=
    hdf.comp y (hg y).differentiableAt
  rw [fderiv_clm_comp hdcomp (differentiableAt_const A)]
  have hd : fderiv ℝ (fun z => fderiv ℝ f (c + A z)) y =
      (fderiv ℝ (fderiv ℝ f) (c + A y)).comp A :=
    (hdf.hasFDerivAt.comp y (hg y)).fderiv
  rw [hd]
  simp

end

end Analysis
end DifferentialGeometry

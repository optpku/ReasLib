/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Sobolev.Translation
public import ReasLib.MeasureTheory.Integral.Schur
public import ReasLib.MeasureTheory.Measure.Haar.Spherical
public import ReasLib.MeasureTheory.Measure.Haar.Radial
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Poincaré estimates from line integrals

On a domain star-shaped at a point, an integral of the derivative against the
Riesz kernel bounds the difference between the value and the mean. On convex
domains this holds at every point, so Schur's test gives an estimate in every
finite exponent at least one. The target may be a real Banach space.
-/

public section

open MeasureTheory Set Filter Metric
open scoped ENNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → F}
  [MeasurableSpace E] [BorelSpace E] {s : Set E} {x : E} {R : ℝ}

/-- Extend the integral along a segment by zero outside the domain. -/
theorem ContDiff.norm_sub_le_integral_fderiv_ray (hu : ContDiff ℝ 1 u)
    (hs : MeasurableSet s) (hx : StarConvex ℝ x s) (ω : sphere (0 : E) 1)
    (r : ℝ) (hr : r ∈ Ioo 0 R) :
    s.indicator (fun y => ‖u x - u y‖) (x + r • (ω : E)) ≤
      ∫ t in Ioo (0 : ℝ) R, s.indicator (fun y => ‖fderiv ℝ u y‖) (x + t • (ω : E)) := by
  let γ := fun t : ℝ => x + t • (ω : E)
  let g := fun y => ‖fderiv ℝ u y‖
  have hg : ∀ t, 0 ≤ s.indicator g (γ t) := fun _ =>
    indicator_nonneg (fun _ _ => norm_nonneg _) _
  by_cases h : x + r • (ω : E) ∈ s
  · rw [indicator_of_mem h]
    refine (hu.norm_sub_le_integral_fderiv_line x (a := (ω : E)) (by simp) hr.1.le).trans ?_
    have hγ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hi : IntegrableOn (fun t => s.indicator g (γ t)) (Ioo 0 R) := by
      have hc : Continuous (g ∘ γ) := (hu.continuous_fderiv one_ne_zero).norm.comp hγ
      refine ((hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).indicator
        (hs.preimage hγ.measurable)).congr_fun ?_ measurableSet_Ioo
      intro t _
      rfl
    refine le_trans (le_of_eq ?_) (setIntegral_mono_set hi (ae_of_all _ hg)
      (Ioo_subset_Ioo_right hr.2.le).eventuallyLE)
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have ht' := hx.add_smul_sub_mem h (div_nonneg ht.1.le hr.1.le)
      ((div_le_one hr.1).mpr ht.2.le)
    rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hr.1.ne'] at ht'
    exact (indicator_of_mem ht' g).symm
  · rw [indicator_of_notMem h]
    exact integral_nonneg hg

variable [FiniteDimensional ℝ E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

local notation "dim" => Module.finrank ℝ E

/-- Representation estimate for a star-shaped measurable set in a ball. -/
theorem ContDiff.norm_sub_setAverage_le_riesz (hu : ContDiff ℝ 1 u)
    (hs : MeasurableSet s) (h₀ : μ s ≠ 0) (hx : StarConvex ℝ x s)
    (hsub : s ⊆ ball x R) (hR : 0 ≤ R) :
    ‖u x - ⨍ y in s, u y ∂μ‖ ≤ (μ.real s)⁻¹ * (R ^ dim / dim) *
      ∫ y in s, ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (dim : ℝ)) ∂μ := by
  have hK := isCompact_closedBall x R
  have hsK := hsub.trans ball_subset_closedBall
  have hi := (hu.continuous.continuousOn.integrableOn_compact (μ := μ) hK).mono_set hsK
  refine (hi.norm_sub_setAverage_le h₀ ((measure_mono hsub).trans_lt measure_ball_lt_top).ne
    (u x)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine μ.setIntegral_le_of_ray_integral hs hsub hR ?_ ?_ (fun _ _ => norm_nonneg _)
    (hu.norm_sub_le_integral_fderiv_ray hs hx)
  · exact ((continuous_const.sub hu.continuous).norm.continuousOn.integrableOn_compact hK).mono_set hsK
  · exact IntegrableOn.continuousOn_mul_of_subset
      (hu.continuous_fderiv one_ne_zero).norm.continuousOn
      ((μ.integrableOn_norm_sub_rpow_ball (by linarith) x x R).mono_set hsub) hK hs hsK

/-- Mass of the kernel on any domain covered by a ball around the pole. -/
theorem MeasureTheory.Measure.integral_riesz_le (hsub : s ⊆ ball x R) (hR : 0 < R) :
    ∫ y in s, ‖x - y‖ ^ (1 - (dim : ℝ)) ∂μ ≤ dim * μ.real (ball 0 1) * R := by
  have hp : -(dim : ℝ) < 1 - (dim : ℝ) := by linarith
  have h := setIntegral_mono_set (μ.integrableOn_norm_sub_rpow_ball hp x x R)
    (Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg _) _) (Eventually.of_forall hsub)
  simpa only [μ.integral_norm_sub_rpow_ball hp hR, add_sub_cancel, Real.rpow_one, div_one] using h

/-- Uniform Riesz potential estimate on a domain with a strict diameter bound. -/
theorem MeasureTheory.Measure.eLpNorm_riesz_le (hs : MeasurableSet s)
    (hD : ∀ x ∈ s, s ⊆ ball x R) (hR : 0 < R) {p : ℝ} (hp : 1 ≤ p)
    {g : E → ℝ} (hg : AEStronglyMeasurable g (μ.restrict s)) :
    eLpNorm (fun x => ∫ y in s, g y * ‖x - y‖ ^ (1 - (dim : ℝ)) ∂μ)
      (ENNReal.ofReal p) (μ.restrict s) ≤ ENNReal.ofReal (dim * μ.real (ball 0 1) * R) *
      eLpNorm g (ENNReal.ofReal p) (μ.restrict s) := by
  let k := fun x y : E => ‖x - y‖ ^ (1 - (dim : ℝ))
  let M := (dim : ℝ) * μ.real (ball 0 1) * R
  let ν := μ.restrict s
  have hr : ∀ᵐ x ∂ν, Integrable (k x) ν ∧ (∫ y, k x y ∂ν) ≤ M := by
    filter_upwards [ae_restrict_mem hs] with x hx
    exact ⟨(μ.integrableOn_norm_sub_rpow_ball (p := 1 - (dim : ℝ)) (by linarith)
      x x R).mono_set (hD x hx), μ.integral_riesz_le (hD x hx) hR⟩
  have hc : ∀ᵐ y ∂ν, Integrable (fun x => k x y) ν ∧ (∫ x, k x y ∂ν) ≤ M := by
    filter_upwards [hr] with y hy
    simpa only [k, norm_sub_rev y] using hy
  simpa only [smul_eq_mul, mul_comm (k _ _)] using eLpNorm_integral_le_of_schur
    (k := k) hp (by unfold Function.uncurry k; fun_prop)
    (fun x y => Real.rpow_nonneg (norm_nonneg _) _) hr hc hg

/-- Poincaré's inequality on any convex measurable domain of positive measure.
The parameter `R` bounds the distance between every pair of points. -/
theorem ContDiff.eLpNorm_sub_setAverage_le (hu : ContDiff ℝ 1 u) (hs : MeasurableSet s)
    (h₀ : μ s ≠ 0) (hconv : Convex ℝ s) (hD : ∀ x ∈ s, s ⊆ ball x R) (hR : 0 < R)
    {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun x => u x - ⨍ y in s, u y ∂μ) (ENNReal.ofReal p) (μ.restrict s) ≤
    ENNReal.ofReal (R ^ (dim + 1) * μ.real (ball 0 1) / μ.real s) *
      eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal p) (μ.restrict s) := by
  let C := (μ.real s)⁻¹ * (R ^ dim / dim)
  let M := (dim : ℝ) * μ.real (ball 0 1) * R
  let V := fun x => ∫ y in s, ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (dim : ℝ)) ∂μ
  have hd : 0 < (dim : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hC : 0 ≤ C := by unfold C; positivity
  have hCM : C * M = R ^ (dim + 1) * μ.real (ball 0 1) / μ.real s := by
    unfold C M
    rw [pow_succ, div_eq_mul_inv, div_eq_mul_inv]
    field_simp
  refine le_trans (b := eLpNorm (C • V) (ENNReal.ofReal p) (μ.restrict s)) ?_ ?_
  · apply eLpNorm_mono_ae_real (hu.continuous.sub continuous_const).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hs] with x hx
    exact hu.norm_sub_setAverage_le_riesz μ hs h₀ (hconv.starConvex hx) (hD x hx) hR.le
  · refine eLpNorm_const_smul_le.trans ?_
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hC, ← hCM, ENNReal.ofReal_mul hC, mul_assoc]
    exact mul_le_mul_right (μ.eLpNorm_riesz_le hs hD hR hp
      (hu.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable) _

/-- Ball version of the representation estimate, independent of center and scale. -/
theorem ContDiff.norm_sub_setAverage_ball_le_riesz (hu : ContDiff ℝ 1 u)
    {z : E} (hx : x ∈ ball z R) :
    ‖u x - ⨍ y in ball z R, u y ∂μ‖ ≤
      2 ^ dim / ((dim : ℝ) * μ.real (ball 0 1)) *
        ∫ y in ball z R, ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (dim : ℝ)) ∂μ := by
  have hR := dist_nonneg.trans_lt (mem_ball.mp hx)
  have h := hu.norm_sub_setAverage_le_riesz μ measurableSet_ball (measure_ball_pos μ z hR).ne'
    ((convex_ball z R).starConvex hx) (ball_subset_ball_two_mul_of_mem hx) (by positivity)
  rw [μ.addHaar_real_ball_of_nonneg z hR.le, mul_pow] at h
  convert h using 2
  field_simp

/-- Poincaré's inequality for Banach-valued functions on balls. -/
theorem ContDiff.eLpNorm_sub_setAverage_ball_le (hu : ContDiff ℝ 1 u) (z : E)
    (hR : 0 < R) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun x => u x - ⨍ y in ball z R, u y ∂μ) (ENNReal.ofReal p) (μ.restrict (ball z R)) ≤
      ENNReal.ofReal (2 ^ (dim + 1) * R) *
        eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal p) (μ.restrict (ball z R)) := by
  have h := hu.eLpNorm_sub_setAverage_le μ measurableSet_ball (measure_ball_pos μ z hR).ne'
    (convex_ball z R) (fun _ hx => ball_subset_ball_two_mul_of_mem hx) (by positivity) hp
  have h₁ : 0 < μ.real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  rw [μ.addHaar_real_ball_of_nonneg z hR.le, mul_pow, pow_succ R] at h
  convert h using 3
  field_simp

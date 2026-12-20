/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import ReasLib.MeasureTheory.Function.LpSeminorm.Power
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # Line integrals and Lᵖ translation estimates

A difference quotient is an average of directional derivatives. Translations
preserve measure, so the power integral on a set is controlled by the power
integral on any set containing the translated segments.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

variable {E F : Type*} [NormedAddCommGroup E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section Line

variable [NormedSpace ℝ E] [CompleteSpace F] {f : E → F}

/-- The fundamental theorem of calculus along a line, with signed displacement. -/
theorem ContDiff.sub_eq_integral_fderiv_line (hf : ContDiff ℝ 1 f) (x a : E) (r : ℝ) :
    f (x + r • a) - f x = ∫ t in (0 : ℝ)..r, fderiv ℝ f (x + t • a) a := by
  have hc : Continuous (fun t : ℝ => fderiv ℝ f (x + t • a) a) :=
    ((hf.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => f (x + s • a))
      (fderiv ℝ f (x + t • a) a) t := by
    have hl : HasDerivAt (fun s : ℝ => x + s • a) a t := by
      simpa using ((hasDerivAt_id t).smul_const a).const_add x
    exact (hf.differentiable_one _).hasFDerivAt.comp_hasDerivAt t hl
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable 0 r)).symm

/-- The fundamental theorem of calculus along an affine segment. -/
theorem ContDiff.sub_eq_integral_fderiv_segment (hf : ContDiff ℝ 1 f) (x a : E) :
    f (x + a) - f x = ∫ t in Ioc (0 : ℝ) 1, fderiv ℝ f (x + t • a) a := by
  simpa [intervalIntegral.integral_of_le zero_le_one] using hf.sub_eq_integral_fderiv_line x a 1

/-- Integrating a derivative bound along a ray of speed at most one. -/
theorem ContDiff.norm_sub_le_integral_fderiv_line (hf : ContDiff ℝ 1 f) (x : E)
    {a : E} (ha : ‖a‖ ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    ‖f x - f (x + r • a)‖ ≤ ∫ t in Ioo (0 : ℝ) r, ‖fderiv ℝ f (x + t • a)‖ := by
  rw [norm_sub_rev, hf.sub_eq_integral_fderiv_line, intervalIntegral.integral_of_le hr,
    integral_Ioc_eq_integral_Ioo]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _) ?_ ?_)
  · exact ((hf.continuous_fderiv one_ne_zero).norm.comp
      (continuous_const.add (continuous_id.smul continuous_const))).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
  · exact ae_of_all _ fun _ => (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) ha)

/-- The arclength parametrization of the segment from `x` to `y`. -/
theorem ContDiff.norm_sub_le_integral_fderiv_segment (hf : ContDiff ℝ 1 f) (x y : E) :
    ‖f x - f y‖ ≤ ∫ t in (0 : ℝ)..‖x - y‖,
      ‖fderiv ℝ f (x + t • (‖x - y‖⁻¹ • (y - x)))‖ := by
  by_cases h : x = y
  · simp [h]
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have ha : ‖‖x - y‖⁻¹ • (y - x)‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm, norm_sub_rev y, inv_mul_cancel₀ hn]
  rw [intervalIntegral.integral_of_le (norm_nonneg _), integral_Ioc_eq_integral_Ioo]
  simpa only [smul_smul ‖x - y‖, mul_inv_cancel₀ hn, one_smul, add_sub_cancel] using
    hf.norm_sub_le_integral_fderiv_line x ha (norm_nonneg (x - y))

/-- The signed increment may point in either direction. -/
theorem ContDiff.inv_smul_sub_eq_integral_fderiv_segment (hf : ContDiff ℝ 1 f)
    (x a : E) {h : ℝ} (hh : h ≠ 0) :
    h⁻¹ • (f (x + h • a) - f x) =
      ∫ t in Ioc (0 : ℝ) 1, fderiv ℝ f (x + (t * h) • a) a := by
  rw [hf.sub_eq_integral_fderiv_segment, ← integral_smul]
  simp only [map_smul, smul_smul, inv_mul_cancel₀ hh, one_smul]

end Line

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [SFinite μ]
  [μ.IsAddRightInvariant] {a : ℝ → E} {g : E → F}

/-- A local estimate for averages of translates, with no support condition on the function. -/
theorem Continuous.lintegral_enorm_rpow_integral_translate_le (hg : Continuous g)
    {p : ℝ} (hp₁ : 1 ≤ p)
    (ha : Continuous a) {U V : Set E} (hV : MeasurableSet V)
    (hUV : ∀ x ∈ U, ∀ t ∈ Ioc (0 : ℝ) 1, x + a t ∈ V) :
    ∫⁻ x in U, ‖∫ t in Ioc (0 : ℝ) 1, g (x + a t)‖ₑ ^ p ∂μ ≤
      ∫⁻ y in V, ‖g y‖ₑ ^ p ∂μ := by
  let ν := volume.restrict (Ioc (0 : ℝ) 1)
  let : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  have hm : Measurable (fun z : E × ℝ => ‖g (z.1 + a z.2)‖ₑ ^ p) :=
    (hg.comp (continuous_fst.add (ha.comp continuous_snd))).enorm.measurable.pow_const p
  calc
    _ ≤ ∫⁻ x in U, ∫⁻ t, ‖g (x + a t)‖ₑ ^ p ∂ν ∂μ := by
      apply lintegral_mono
      intro x
      exact enorm_integral_rpow_le_lintegral (μ := ν) hp₁
        (hg.comp (continuous_const.add ha)).aestronglyMeasurable
    _ = ∫⁻ t, ∫⁻ x in U, ‖g (x + a t)‖ₑ ^ p ∂μ ∂ν :=
      lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ _t, ∫⁻ y in V, ‖g y‖ₑ ^ p ∂μ ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hsub : U ⊆ (· + a t) ⁻¹' V := fun x hx => hUV x hx t ht
      have hp := (measurePreserving_add_right μ (a t)).restrict_preimage hV
      exact (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl).trans_eq
        (hp.lintegral_comp (hg.enorm.measurable.pow_const p))
    _ = _ := by simp

theorem Continuous.lintegral_enorm_sq_integral_translate_le (hg : Continuous g)
    (ha : Continuous a) {U V : Set E} (hV : MeasurableSet V)
    (hUV : ∀ x ∈ U, ∀ t ∈ Ioc (0 : ℝ) 1, x + a t ∈ V) :
    ∫⁻ x in U, ‖∫ t in Ioc (0 : ℝ) 1, g (x + a t)‖ₑ ^ 2 ∂μ ≤
      ∫⁻ y in V, ‖g y‖ₑ ^ 2 ∂μ := by
  simpa only [ENNReal.rpow_two] using hg.lintegral_enorm_rpow_integral_translate_le
    (μ := μ) (by norm_num : (1 : ℝ) ≤ 2) ha hV hUV

/-- Averaging a path of translations is contractive on every finite Lᵖ space. -/
theorem Continuous.eLpNorm_integral_translate_le_of_finite (hg : Continuous g) (ha : Continuous a)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞)
    (hgm : AEStronglyMeasurable g μ) {f : E → F} (hfm : AEStronglyMeasurable f μ)
    (hf : ∀ x, f x = ∫ t in Ioc (0 : ℝ) 1, g (x + a t)) :
    eLpNorm f p μ ≤ eLpNorm g p μ := by
  have hp₁ : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono ht hp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans_le hp).ne' ht hfm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans_le hp).ne' ht hgm]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  simpa only [hf, Measure.restrict_univ] using hg.lintegral_enorm_rpow_integral_translate_le
    (μ := μ) hp₁ ha (U := univ) MeasurableSet.univ (fun _ _ _ _ => mem_univ _)

/-- The global L² contraction, formulated using a representative of the average. -/
theorem Continuous.eLpNorm_integral_translate_le (hg : Continuous g) (ha : Continuous a)
    (hgm : AEStronglyMeasurable g μ) {f : E → F} (hfm : AEStronglyMeasurable f μ)
    (hf : ∀ x, f x = ∫ t in Ioc (0 : ℝ) 1, g (x + a t)) :
    eLpNorm f 2 μ ≤ eLpNorm g 2 μ := by
  exact hg.eLpNorm_integral_translate_le_of_finite ha (by norm_num) (by simp) hgm hfm hf

/-- Translation in Lᵖ is controlled by the derivative, even when the
function itself is not in Lᵖ. -/
theorem ContDiff.eLpNorm_translate_sub_le
    [NormedSpace ℝ E] [CompleteSpace F] [SecondCountableTopology E] (hg : ContDiff ℝ 1 g)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞) (v : E) :
    eLpNorm (fun x => g (x + v) - g x) p μ ≤ ENNReal.ofReal ‖v‖ * eLpNorm (fderiv ℝ g) p μ := by
  have hd := hg.continuous_fderiv one_ne_zero
  have he := hd.clm_apply (continuous_const (y := v))
  have hc : Continuous (fun x => g (x + v) - g x) :=
    (hg.continuous.comp (continuous_id.add continuous_const)).sub hg.continuous
  refine (he.eLpNorm_integral_translate_le_of_finite
    (a := fun t : ℝ => t • v) (by fun_prop) hp ht he.aestronglyMeasurable
    hc.aestronglyMeasurable (fun x => hg.sub_eq_integral_fderiv_segment x v)).trans ?_
  rw [← eLpNorm_norm _ hd.aestronglyMeasurable, show ENNReal.ofReal ‖v‖ = ‖(‖v‖ : ℝ)‖ₑ by simp [← ofReal_norm],
    ← eLpNorm_const_smul]
  exact eLpNorm_mono he.aestronglyMeasurable fun x => by
    simpa only [Pi.smul_apply, norm_smul, norm_norm, mul_comm] using
      (fderiv ℝ g x).le_opNorm v

/-- A translate beyond the support diameter gives a Poincaré bound for
zero boundary values. No dimension restriction on the exponent is needed. -/
theorem ContDiff.eLpNorm_le_of_support_diam_lt [NormedSpace ℝ E] [CompleteSpace F]
    [Nontrivial E] [SecondCountableTopology E] (hg : ContDiff ℝ 1 g)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞) {s : Set E} {D : ℝ}
    (hs : tsupport g ⊆ s) (hD : 0 ≤ D) (hd : ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ < D) :
    eLpNorm g p (μ.restrict s) ≤ ENNReal.ofReal D * eLpNorm (fderiv ℝ g) p (μ.restrict s) := by
  obtain ⟨v, hv⟩ := exists_norm_eq E hD
  have hs' : Function.support g ⊆ s := subset_closure.trans hs
  have hdf : Function.support (fderiv ℝ g) ⊆ s :=
    fun _ hx => hs (of_not_not fun h => hx (fderiv_of_notMem_tsupport (𝕜 := ℝ) (f := g) h))
  rw [eLpNorm_restrict_eq_of_support_subset hg.continuous.aestronglyMeasurable hs',
    eLpNorm_restrict_eq_of_support_subset (hg.continuous_fderiv one_ne_zero).aestronglyMeasurable hdf,
    ← hv]
  refine le_trans (eLpNorm_mono hg.continuous.aestronglyMeasurable ?_)
    (hg.eLpNorm_translate_sub_le hp ht v)
  intro x
  by_cases hx : g x = 0
  · simp [hx]
  have hz : g (x + v) = 0 := by
    by_contra hz
    exact hv.not_lt (by simpa using hd (x + v) (hs' hz) x (hs' hx))
  simp [hz]

/-- An integrable derivative suffices for the translation estimate. Neither the
function nor its translates need to be integrable on their own. -/
theorem ContDiff.integral_norm_translate_sub_le_of_integrable
    [NormedSpace ℝ E] [CompleteSpace F] [SecondCountableTopology E] (hg : ContDiff ℝ 1 g)
    (hd : Integrable (fun x => ‖fderiv ℝ g x‖) μ) (v : E) :
    (∫ x, ‖g (x + v) - g x‖ ∂μ) ≤ (∫ x, ‖fderiv ℝ g x‖ ∂μ) * ‖v‖ := by
  let ν := volume.restrict (Ioc (0 : ℝ) 1)
  let : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  rw [← integral_mul_const]
  refine (hd.mul_const ‖v‖).integral_le_of_le_average (ν := ν)
    (T := fun t : ℝ => fun x => x + t • v) (by unfold Function.uncurry; fun_prop)
    (ae_of_all _ fun t => (measurePreserving_add_right μ (t • v)).map_eq)
    (ae_of_all _ fun _ => norm_nonneg _) ?_
  filter_upwards with x
  rw [hg.sub_eq_integral_fderiv_segment]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _) ?_ (ae_of_all _ fun _ => ContinuousLinearMap.le_opNorm _ _))
  exact (((hg.continuous_fderiv one_ne_zero).norm.comp
    (continuous_const.add (continuous_id.smul continuous_const))).mul continuous_const).integrableOn_Ioc

namespace ContDiff

/-- For a real-valued C¹ function of compact support on Euclidean space, the L¹ norm
with respect to Euclidean volume of its displacement by translation by `a` is
bounded by `‖a‖` times the integral of the operator norm of its Fréchet derivative.
The estimate uses the fundamental theorem of calculus and translation invariance of volume. -/
lemma integral_norm_translate_sub_le {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (a : EuclideanSpace ℝ (Fin d)) :
    (∫ x, ‖g (x + a) - g x‖) ≤ (∫ x, ‖fderiv ℝ g x‖) * ‖a‖ := by
  exact hg.integral_norm_translate_sub_le_of_integrable
    ((hg.continuous_fderiv one_ne_zero).norm.integrable_of_hasCompactSupport (hc.fderiv ℝ).norm) a

end ContDiff

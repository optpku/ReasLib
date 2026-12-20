/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convolution.Euclidean
public import ReasLib.Analysis.Distribution.AdmissibleDivergence
public import ReasLib.Analysis.Distribution.BoundedVariation.Normed
public import ReasLib.Analysis.Distribution.DivergencePairing.Basic
public import ReasLib.Analysis.Distribution.TotalVariation.Smooth
public import ReasLib.Analysis.Sobolev.Translation
public import ReasLib.MeasureTheory.Measure.EuclideanDomain

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Mollification of Euclidean BV functions

Nonnegative normalized convolution controls the variation and the integral of the
derivative norm. For BV functions vanishing almost everywhere off a compact set,
these bounds give quantitative estimates for translations and mollification in `L¹`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Convolution Topology

namespace VariationalRegularization

variable {d : ℕ}

/-- The `L¹` class of a volume-integrable scalar on the whole Euclidean domain. -/
@[expose] def toWholeSpaceL1 (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Integrable f) :
    Lp ℝ 1 (domainMeasure (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))) :=
  (memLp_one_iff_integrable.2
    (show Integrable f (domainMeasure (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))) by
      simpa only [domainMeasure_top_eq_volume] using hf)).toLp f

/-- The whole-space `L¹` class of `f` represents `f` almost everywhere for Euclidean volume. -/
lemma toWholeSpaceL1_ae (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Integrable f) :
    toWholeSpaceL1 f hf =ᵐ[volume] f := by
  have h :
      (toWholeSpaceL1 f hf : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[domainMeasure (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))] f :=
    MemLp.coeFn_toLp _
  simpa only [domainMeasure_top_eq_volume] using h

namespace BV

/-- The `L¹` representative of a whole-space BV function is volume-integrable. -/
lemma integrable_toL1_top (u : BV (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))) :
    Integrable (u.toL1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
  simpa only [domainMeasure_top_eq_volume] using (memLp_one_iff_integrable.1 (Lp.memLp u.toL1))

/-- Convolution by a nonnegative integrable kernel of mass one gives a function whose
total variation is bounded by the original whole-space BV norm. -/
lemma totalVariation_convolution_le (u : BV (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))))
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : Integrable ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∫ x, ρ x = 1) :
    totalVariation (toWholeSpaceL1 (ρ ⋆ (u.toL1 : EuclideanSpace ℝ (Fin d) → ℝ))
      (hρ.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) (integrable_toL1_top u))) ≤
      (‖u‖ : EReal) := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := u.toL1
  have hf : Integrable f := integrable_toL1_top u
  apply totalVariation_le_of_forall_admissibleDivergencePairing_le
  intro v
  have hpoint (z : EuclideanSpace ℝ (Fin d)) : (∫ y, f y * admissibleDivergence v (y + z)) ≤ ‖u‖ := by
    have hp := admissibleDivergencePairing_le_totalVariation u.toL1 (v.translate z)
    have hbound := hp.trans (BV.lpTotalVariation_le_coe_norm u)
    have hb : admissibleDivergencePairing u.toL1 (v.translate z) ≤ ‖u‖ := by
      exact_mod_cast hbound
    simpa only [admissibleDivergencePairing_def, domainMeasure_top_eq_volume,
      admissibleDivergence_translate] using hb
  have hconv : Integrable (ρ ⋆ f) := hρ.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf
  have hcoe := toWholeSpaceL1_ae (ρ ⋆ f) hconv
  have hpair : admissibleDivergencePairing (toWholeSpaceL1 (ρ ⋆ f) hconv) v =
      ∫ x, (ρ ⋆ f) x * admissibleDivergence v x := by
    let gfun : EuclideanSpace ℝ (Fin d) → ℝ := toWholeSpaceL1 (ρ ⋆ f) hconv
    change (∫ x, gfun x * admissibleDivergence v x
      ∂domainMeasure (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))) = _
    rw [domainMeasure_top_eq_volume]
    exact integral_congr_ae (hcoe.fun_mul EventuallyEq.rfl)
  rw [hpair, integral_convolution_mul_eq hf hρ (admissibleDivergenceContinuous v)
    (admissibleDivergenceHasCompactSupport v)]
  have hbound := integral_mono
    (integrable_mul_integral_mul_add hf hρ (admissibleDivergenceContinuous v)
      (admissibleDivergenceHasCompactSupport v)) (hρ.mul_const ‖u‖)
    (fun z ↦ mul_le_mul_of_nonneg_left (hpoint z) (hρ0 z))
  simp only [integral_mul_const, hρ1, one_mul] at hbound
  exact_mod_cast hbound

/-- For a compactly supported convolution of a whole-space BV function with a compactly
supported nonnegative `C¹` kernel of mass one, the integral of the derivative norm
is bounded by the original BV norm. -/
lemma integral_norm_fderiv_convolution_le (u : BV (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))))
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∫ x, ρ x = 1)
    (hg : HasCompactSupport (ρ ⋆ (u.toL1 : EuclideanSpace ℝ (Fin d) → ℝ))) :
    (∫ x, ‖fderiv ℝ (ρ ⋆ (u.toL1 : EuclideanSpace ℝ (Fin d) → ℝ)) x‖) ≤ ‖u‖ := by
  have hρi : Integrable ρ := hρ.continuous.integrable_of_hasCompactSupport hc
  have hgi := hρi.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) (integrable_toL1_top u)
  have hgs : ContDiff ℝ 1 (ρ ⋆ (u.toL1 : EuclideanSpace ℝ (Fin d) → ℝ)) :=
    hc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ (integrable_toL1_top u).locallyIntegrable
  have heq := totalVariation_toReal_eq_integral_norm_fderiv
    (Ω := (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))) hgs hg (subset_univ _)
  have htv := totalVariation_convolution_le u hρi hρ0 hρ1
  have hbot : totalVariation (toWholeSpaceL1 (ρ ⋆ (u.toL1 : EuclideanSpace ℝ (Fin d) → ℝ)) hgi) ≠ ⊥ :=
    ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (totalVariation_nonneg _))
  have hb := EReal.toReal_le_toReal htv hbot (EReal.coe_ne_top ‖u‖)
  have heq' : (totalVariation (toWholeSpaceL1 (ρ ⋆ (u.toL1 : EuclideanSpace ℝ (Fin d) → ℝ)) hgi)).toReal =
      ∫ x, ‖fderiv ℝ (ρ ⋆ (u.toL1 : EuclideanSpace ℝ (Fin d) → ℝ)) x‖ := by
    simpa only [toWholeSpaceL1, domainMeasure_top_eq_volume] using heq
  simpa only [heq', EReal.toReal_coe] using hb

/-- The `L¹` displacement of a whole-space BV function vanishing almost everywhere off a
compact set is bounded by its BV norm times the length of the translation. The proof uses
smooth convolution, the fundamental theorem of calculus, and Fatou’s lemma. -/
lemma integral_norm_translate_sub_le (u : BV (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hs : ∀ᵐ x ∂volume, x ∉ K → u.toL1 x = 0) (a : EuclideanSpace ℝ (Fin d)) :
    (∫ x, ‖u.toL1 (x + a) - u.toL1 x‖) ≤ ‖u‖ * ‖a‖ := by
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := fun n ↦
    ⟨(1 / ((n : ℝ) + 1)) / 2, 1 / ((n : ℝ) + 1), by positivity,
      by
        have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith⟩
  let g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n ↦ (φ n).normed volume ⋆ (u.toL1 : EuclideanSpace ℝ (Fin d) → ℝ)
  have hf := integrable_toL1_top u
  have hgs (n : ℕ) : ContDiff ℝ 1 (g n) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ n).contDiff_normed hf.locallyIntegrable
  have hgc (n : ℕ) : HasCompactSupport (g n) :=
    HasCompactSupport.convolution_of_ae_eq_zero_off_compact (φ n).hasCompactSupport_normed hK hs
  have hgi (n : ℕ) : Integrable (g n) :=
    (φ n).integrable_normed.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf
  have hbound (n : ℕ) : eLpNorm (fun x ↦ g n (x + a) - g n x) 1 volume ≤
      ENNReal.ofReal (‖u‖ * ‖a‖) := by
    have hFTC := ContDiff.integral_norm_translate_sub_le (hgs n) (hgc n) a
    have hgrad := integral_norm_fderiv_convolution_le u (φ n).hasCompactSupport_normed
      (φ n).contDiff_normed (φ n).nonneg_normed (φ n).integral_normed (hgc n)
    have hi : Integrable (fun x ↦ g n (x + a) - g n x) := (hgi n |>.comp_add_right a).sub (hgi n)
    rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hi]
    exact ENNReal.ofReal_le_ofReal (hFTC.trans (mul_le_mul_of_nonneg_right hgrad (norm_nonneg a)))
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun n ↦ g n x) atTop (nhds (u.toL1 x)) := by
    apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := φ) (K := 2) (by simpa [φ] using (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (nhds 0)))
      (.of_forall fun n ↦ by dsimp [φ]; linarith) hf.locallyIntegrable
  have hpres := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d))) a
  have hlimShift := hpres.quasiMeasurePreserving.tendsto_ae.eventually hlim
  have hlimSub : ∀ᵐ x ∂volume,
      Tendsto (fun n ↦ g n (x + a) - g n x) atTop (nhds (u.toL1 (x + a) - u.toL1 x)) := by
    filter_upwards [hlim, hlimShift] with x hx hxa
    exact hxa.sub hx
  have hi : Integrable (fun x ↦ u.toL1 (x + a) - u.toL1 x) := (hf.comp_add_right a).sub hf
  have hb := Lp.eLpNorm_le_of_ae_tendsto (p := (1 : ENNReal))
    (.of_forall hbound)
    (fun n ↦ ((hgs n).continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable.sub
      (hgs n).continuous.aestronglyMeasurable) hi.aestronglyMeasurable hlimSub
  rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hi] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg u) (norm_nonneg a))).1 hb

/-- A nonnegative normalized `C¹` kernel supported in the closed ball of radius `r`
approximates a whole-space BV function vanishing almost everywhere off a compact set in
`L¹` with error at most `r * ‖u‖`. -/
lemma integral_norm_sub_convolution_le (u : BV (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hs : ∀ᵐ x ∂volume, x ∉ K → u.toL1 x = 0)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hc : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∫ x, ρ x = 1)
    {r : ℝ} (hr : Function.support ρ ⊆ Metric.closedBall 0 r) :
    (∫ x, ‖u.toL1 x - (ρ ⋆ (u.toL1 : EuclideanSpace ℝ (Fin d) → ℝ)) x‖) ≤ r * ‖u‖ := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := u.toL1
  have hf := integrable_toL1_top u
  have hρi : Integrable ρ := hρ.continuous.integrable_of_hasCompactSupport hc
  have hgi : Integrable (ρ ⋆ f) := hρi.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf
  let F : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) → ℝ := fun p ↦ ρ p.2 * (f p.1 - f (p.1 - p.2))
  have hFi : Integrable F (volume.prod volume) := by
    apply ((hf.mul_prod hρi).sub
      (hρi.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hf)).congr
    exact .of_forall fun p ↦ by dsimp [F]; ring
  have heq (x : EuclideanSpace ℝ (Fin d)) : f x - (ρ ⋆ f) x = ∫ z, F (x, z) := by
    have hx : Integrable (fun z ↦ ρ z * f (x - z)) :=
      hc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ.continuous hf.locallyIntegrable x
    simp only [F, mul_sub, integral_sub (hρi.mul_const (f x)) hx, integral_mul_const,
      hρ1, one_mul, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hmono : (∫ x, ‖f x - (ρ ⋆ f) x‖) ≤ ∫ x, ∫ z, ‖F (x, z)‖ := by
    apply integral_mono (hf.sub hgi).norm hFi.integral_norm_prod_left
    intro x
    change ‖f x - (ρ ⋆ f) x‖ ≤ ∫ z, ‖F (x, z)‖
    rw [heq]
    exact norm_integral_le_integral_norm _
  refine hmono.trans ?_
  rw [integral_integral_swap (f := fun x z ↦ ‖F (x, z)‖) hFi.norm]
  have hinner (z : EuclideanSpace ℝ (Fin d)) : (∫ x, ‖F (x, z)‖) ≤ ρ z * (r * ‖u‖) := by
    have he : (∫ x, ‖F (x, z)‖) = ρ z * ∫ x, ‖f (x - z) - f x‖ := by
      simp only [F, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hρ0 z), norm_sub_rev,
        integral_const_mul]
    rw [he]
    by_cases hz : ρ z = 0
    · simp [hz]
    have hzr : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall] using hr hz
    have hb := integral_norm_translate_sub_le u hK hs (-z)
    simp only [← sub_eq_add_neg] at hb
    refine mul_le_mul_of_nonneg_left (hb.trans ?_) (hρ0 z)
    calc
      ‖u‖ * ‖-z‖ = ‖u‖ * ‖z‖ := congrArg (‖u‖ * ·) (_root_.norm_neg z)
      _ ≤ ‖u‖ * r := mul_le_mul_of_nonneg_left hzr (norm_nonneg u)
      _ = r * ‖u‖ := mul_comm _ _
  have hb := integral_mono hFi.integral_norm_prod_right (hρi.mul_const (r * ‖u‖)) hinner
  simpa only [integral_mul_const, hρ1, one_mul] using hb

end BV

end VariationalRegularization

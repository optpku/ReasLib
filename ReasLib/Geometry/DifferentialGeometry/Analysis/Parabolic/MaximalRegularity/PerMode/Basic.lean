/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.SpecialFunctions.ExponentialIntegrals
import ReasLib.Analysis.InnerProductSpace.Energy
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Basic
import ReasLib.MeasureTheory.Integral.Schur
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section

open Set MeasureTheory Filter intervalIntegral
open scoped Topology ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace MaximalRegularity

def perModeConvolution (lam : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.exp (-(lam * (t - s))) * f s

theorem perModeConvolution_def (lam : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    perModeConvolution lam f t = ∫ s in (0 : ℝ)..t, Real.exp (-(lam * (t - s))) * f s :=
  rfl

@[simp]
theorem perModeConvolution_zero_left (lam : ℝ) (f : ℝ → ℝ) :
    perModeConvolution lam f 0 = 0 := by
  simp [perModeConvolution]

private theorem kernel_factor (lam t s : ℝ) :
    Real.exp (-(lam * (t - s))) = Real.exp (-(lam * t)) * Real.exp (lam * s) := by
  rw [← Real.exp_add]
  ring_nf

theorem perModeConvolution_factor (lam : ℝ) (f : ℝ → ℝ) :
    perModeConvolution lam f = fun t => Real.exp (-(lam * t)) *
      ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * f s := by
  funext t
  rw [perModeConvolution, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun s _ => by rw [kernel_factor, mul_assoc]

section Continuity

variable {f : ℝ → ℝ}

theorem continuous_kernel_mul (lam t : ℝ) (hf : Continuous f) :
    Continuous (fun s => Real.exp (-(lam * (t - s))) * f s) := by
  fun_prop

theorem intervalIntegrable_kernel_mul (lam t : ℝ) (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable (fun s => Real.exp (-(lam * (t - s))) * f s) volume a b :=
  (continuous_kernel_mul lam t hf).intervalIntegrable a b

theorem continuous_perModeConvolution (lam : ℝ) (hf : Continuous f) :
    Continuous (perModeConvolution lam f) := by
  rw [perModeConvolution_factor]
  have hg : Continuous (fun s => Real.exp (lam * s) * f s) := by fun_prop
  have hcont : Continuous (fun t => ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * f s) :=
    continuous_primitive (fun a b => (hg.intervalIntegrable a b)) 0
  fun_prop

theorem continuousOn_perModeConvolution (lam T : ℝ) (hf : Continuous f) :
    ContinuousOn (perModeConvolution lam f) (Set.Icc (0 : ℝ) T) :=
  (continuous_perModeConvolution lam hf).continuousOn

end Continuity

theorem kernelIntegral_space (lam t : ℝ) :
    ∫ s in (0 : ℝ)..t, lam * Real.exp (-(lam * (t - s)))
      = 1 - Real.exp (-(lam * t)) := by
  simpa using intervalIntegral.integral_mul_exp_neg_mul_sub_left lam 0 t

theorem kernelIntegral_space_le_one (lam t : ℝ) :
    ∫ s in (0 : ℝ)..t, lam * Real.exp (-(lam * (t - s))) ≤ 1 := by
  rw [kernelIntegral_space]
  have : (0 : ℝ) ≤ Real.exp (-(lam * t)) := (Real.exp_pos _).le
  linarith

theorem kernelIntegral_space_nonneg {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    0 ≤ ∫ s in (0 : ℝ)..t, lam * Real.exp (-(lam * (t - s))) := by
  rw [kernelIntegral_space]
  have h : Real.exp (-(lam * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  linarith

theorem kernelIntegral_time_le_one (lam s T : ℝ) :
    ∫ t in s..T, lam * Real.exp (-(lam * (t - s))) ≤ 1 := by
  rw [intervalIntegral.integral_mul_exp_neg_mul_sub]
  have : (0 : ℝ) ≤ Real.exp (-(lam * (T - s))) := (Real.exp_pos _).le
  linarith

theorem weighted_cauchy_schwarz_on {w g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : ContinuousOn w (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hwpos : ∀ x ∈ Set.Icc a b, 0 ≤ w x) :
    (∫ x in a..b, w x * g x) ^ 2
      ≤ (∫ x in a..b, w x) * ∫ x in a..b, w x * g x ^ 2 := by
  simp only [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact MeasureTheory.integral_mul_sq_le (hw.integrableOn_Icc)
    ((ae_restrict_mem measurableSet_Icc).mono hwpos) ((hw.mul (hg.pow 2)).integrableOn_Icc)

theorem weighted_cauchy_schwarz {w g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : Continuous w) (hg : Continuous g) (hwpos : ∀ x ∈ Set.Icc a b, 0 ≤ w x) :
    (∫ x in a..b, w x * g x) ^ 2
      ≤ (∫ x in a..b, w x) * ∫ x in a..b, w x * g x ^ 2 := by
  exact weighted_cauchy_schwarz_on hab hw.continuousOn hg.continuousOn hwpos

section Estimate

variable {f : ℝ → ℝ}

theorem perModeConvolution_sq_le_kernel_integral (lam : ℝ) (hlam : 0 ≤ lam)
    (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t) :
    (lam * perModeConvolution lam f t) ^ 2
      ≤ ∫ s in (0 : ℝ)..t, lam * Real.exp (-(lam * (t - s))) * f s ^ 2 := by
  rw [perModeConvolution, ← intervalIntegral.integral_const_mul]
  simp only [← mul_assoc]
  have h : ∀ s ∈ Icc 0 t, 0 ≤ lam * Real.exp (-(lam * (t - s))) :=
    fun _ _ => mul_nonneg hlam (Real.exp_pos _).le
  refine (weighted_cauchy_schwarz ht (by fun_prop) hf h).trans ?_
  exact mul_le_of_le_one_left
    (intervalIntegral.integral_nonneg ht fun s hs => mul_nonneg (h s hs) (sq_nonneg _))
    (kernelIntegral_space_le_one lam t)

open TimeSobolev

/-- The causal exponential has row and column masses at most one. Schur's
test thus gives the same contraction on every finite Lᵖ space with p ≥ 1. -/
theorem eLpNorm_mul_perModeConvolution_le {p T : ℝ} (hp : 1 ≤ p) {lam : ℝ} (hlam : 0 ≤ lam)
    (hf : AEStronglyMeasurable f (timeMeasure T)) :
    eLpNorm (fun t => lam * perModeConvolution lam f t) (ENNReal.ofReal p) (timeMeasure T) ≤
      eLpNorm f (ENNReal.ofReal p) (timeMeasure T) := by
  let k (t s : ℝ) := (Iic t).indicator (fun u => lam * Real.exp (-(lam * (t - u)))) s
  have hrow {t : ℝ} (ht : t ∈ Icc 0 T) (g : ℝ → ℝ) :
      (∫ s, k t s * g s ∂timeMeasure T) =
        ∫ s in (0 : ℝ)..t, lam * Real.exp (-(lam * (t - s))) * g s := by
    have he : Iic t ∩ Icc (0 : ℝ) T = Icc 0 t := by ext u; simp; grind
    simp only [k, ← Set.indicator_mul_left, timeMeasure]
    rw [MeasureTheory.integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      he, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ht.1]
  have hrepr : (fun t => lam * perModeConvolution lam f t) =ᵐ[timeMeasure T]
      fun t => ∫ s, k t s • f s ∂timeMeasure T := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [smul_eq_mul, hrow ht f, perModeConvolution,
      ← intervalIntegral.integral_const_mul, mul_assoc]
  rw [eLpNorm_congr_ae hrepr]
  refine (eLpNorm_integral_le_of_schur (C := 1) hp ?_ ?_ ?_ ?_ hf).trans (by simp)
  · simp only [k, Set.indicator, Set.mem_Iic]
    exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      (by fun_prop) measurable_const
  · intro t s
    exact Set.indicator_nonneg (fun _ _ => mul_nonneg hlam (Real.exp_pos _).le) _
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    refine ⟨Integrable.indicator ?_ measurableSet_Iic, ?_⟩
    · exact ContinuousOn.integrableOn_Icc (by fun_prop)
    · have he := hrow ht (fun _ => 1)
      simp only [mul_one] at he
      exact he.trans_le (kernelIntegral_space_le_one lam t)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have he : Ici s ∩ Icc (0 : ℝ) T = Icc s T := by ext u; simp; grind
    have hk : (fun t => k t s) =
        (Ici s).indicator (fun t => lam * Real.exp (-(lam * (t - s)))) := by
      ext t
      simp [k, Set.indicator]
    rw [hk]
    refine ⟨Integrable.indicator ?_ measurableSet_Ici, ?_⟩
    · exact ContinuousOn.integrableOn_Icc (by fun_prop)
    · rw [timeMeasure, MeasureTheory.integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
        he, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.2]
      exact kernelIntegral_time_le_one lam s T

theorem perModeConvolution_sq_integral_le_of_memLp {lam T : ℝ} (hlam : 0 ≤ lam)
    (hf : MemLp f 2 (timeMeasure T)) :
    (∫ t, (lam * perModeConvolution lam f t) ^ 2 ∂timeMeasure T) ≤
      ∫ t, f t ^ 2 ∂timeMeasure T := by
  have h := eLpNorm_mul_perModeConvolution_le (by norm_num : (1 : ℝ) ≤ 2) hlam
    hf.aestronglyMeasurable
  norm_num at h
  have hi : MemLp (fun t => lam * perModeConvolution lam f t) 2 (timeMeasure T) :=
    h.trans_lt hf.eLpNorm_lt_top
  rw [hi.integral_sq_eq_eLpNorm_toReal_sq, hf.integral_sq_eq_eLpNorm_toReal_sq]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hf.eLpNorm_ne_top h) 2

theorem perModeConvolution_sq_integral_le (lam : ℝ) (hlam : 0 ≤ lam)
    (hf : Continuous f) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, (lam * perModeConvolution lam f t) ^ 2
      ≤ ∫ t in (0 : ℝ)..T, f t ^ 2 := by
  simp only [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
  exact perModeConvolution_sq_integral_le_of_memLp hlam
    (memLp_of_continuousOn hf.continuousOn)

end Estimate

section Derivative

variable {f : ℝ → ℝ}

theorem perModeConvolution_hasDerivAt (lam : ℝ) (hf : Continuous f) (t : ℝ) :
    HasDerivAt (perModeConvolution lam f)
      (f t - lam * perModeConvolution lam f t) t := by
  set ψ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * f s with hψ_def
  have hg : Continuous (fun s => Real.exp (lam * s) * f s) := by fun_prop
  have hsplit : perModeConvolution lam f = fun t => Real.exp (-(lam * t)) * ψ t :=
    perModeConvolution_factor lam f
  have hψ_deriv : HasDerivAt ψ (Real.exp (lam * t) * f t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable 0 t)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hpre_deriv : HasDerivAt (fun t => Real.exp (-(lam * t)))
      (Real.exp (-(lam * t)) * -lam) t := by
    simpa using ((hasDerivAt_id' t).const_mul lam).neg.exp
  rw [hsplit]
  convert hpre_deriv.mul hψ_deriv using 1
  rw [← mul_assoc (Real.exp _) (Real.exp _), ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_mul]
  ring

theorem perModeConvolution_hasDerivWithinAt (lam : ℝ) (hf : Continuous f) (T t : ℝ) :
    HasDerivWithinAt (perModeConvolution lam f)
      (f t - lam * perModeConvolution lam f t) (Set.Icc (0 : ℝ) T) t :=
  (perModeConvolution_hasDerivAt lam hf t).hasDerivWithinAt

theorem continuous_perModeConvolution_deriv (lam : ℝ) (hf : Continuous f) :
    Continuous (fun t => f t - lam * perModeConvolution lam f t) :=
  hf.sub (continuous_const.mul (continuous_perModeConvolution lam hf))

/-- Exact energy identity for a scalar mode, including the terminal trace. -/
theorem perModeConvolution_energy (lam : ℝ) (hf : Continuous f) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, f t ^ 2) =
      (∫ t in (0 : ℝ)..T, (f t - lam * perModeConvolution lam f t) ^ 2) +
      (∫ t in (0 : ℝ)..T, (lam * perModeConvolution lam f t) ^ 2) +
      lam * (perModeConvolution lam f T) ^ 2 := by
  simpa [Real.norm_eq_abs, mul_pow] using intervalIntegral.integral_norm_sq_add_smul hT
      (continuous_perModeConvolution_deriv lam hf).continuousOn
      (fun t _ => perModeConvolution_hasDerivAt lam hf t) lam

theorem perModeConvolution_deriv_sq_add_sq_le (lam : ℝ) (hlam : 0 ≤ lam)
    (hf : Continuous f) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, (f t - lam * perModeConvolution lam f t) ^ 2) +
      (∫ t in (0 : ℝ)..T, (lam * perModeConvolution lam f t) ^ 2) ≤
      ∫ t in (0 : ℝ)..T, f t ^ 2 := by
  exact le_trans (le_add_of_nonneg_right (mul_nonneg hlam (sq_nonneg _)))
    (perModeConvolution_energy lam hf hT).ge

theorem perModeConvolution_deriv_sq_integral_le (lam : ℝ) (hlam : 0 ≤ lam)
    (hf : Continuous f) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, (f t - lam * perModeConvolution lam f t) ^ 2
      ≤ 4 * ∫ t in (0 : ℝ)..T, f t ^ 2 := by
  refine (le_add_of_nonneg_right (intervalIntegral.integral_nonneg hT fun _ _ =>
    sq_nonneg _)).trans ((perModeConvolution_deriv_sq_add_sq_le lam hlam hf hT).trans ?_)
  exact le_mul_of_one_le_left (intervalIntegral.integral_nonneg hT fun _ _ => sq_nonneg _)
    (by norm_num)

end Derivative

section Smoothness

private theorem perModeConvolution_contDiff_natCast (lam : ℝ) :
    ∀ (k : ℕ) (f : ℝ → ℝ), ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) f →
      ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) (perModeConvolution lam f) := by
  intro k
  induction k with
  | zero =>
      intro f hf
      rw [Nat.cast_zero, contDiff_zero] at hf ⊢
      exact continuous_perModeConvolution lam hf
  | succ k ih =>
      intro f hf
      have hfcont : Continuous f := hf.continuous
      have hf_low : ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) f :=
        hf.of_le (by rw [Nat.cast_succ]; exact le_self_add)
      have hphi_low : ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) (perModeConvolution lam f) :=
        ih f hf_low
      have hderiv_eq : deriv (perModeConvolution lam f)
          = fun t => f t - lam * perModeConvolution lam f t :=
        deriv_eq (fun t => perModeConvolution_hasDerivAt lam hfcont t)
      have hdiff : Differentiable ℝ (perModeConvolution lam f) :=
        fun t => (perModeConvolution_hasDerivAt lam hfcont t).differentiableAt
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨hdiff, fun hω => absurd hω (by simp), ?_⟩
      rw [hderiv_eq]
      exact hf_low.sub (contDiff_const.mul hphi_low)

theorem perModeConvolution_contDiff_of_contDiff (n : ℕ∞) (lam : ℝ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ n f) : ContDiff ℝ n (perModeConvolution lam f) := by
  induction n using ENat.recTopCoe with
  | top =>
      rw [show ((⊤ : ℕ∞) : WithTop ℕ∞) = ∞ from rfl, contDiff_infty] at hf ⊢
      exact fun k => perModeConvolution_contDiff_natCast lam k f (hf k)
  | coe k => exact perModeConvolution_contDiff_natCast lam k f hf

theorem perModeConvolution_contDiff_top (lam : ℝ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (perModeConvolution lam f) :=
  perModeConvolution_contDiff_of_contDiff ⊤ lam f hf

end Smoothness

end MaximalRegularity
end Parabolic
end Analysis
end DifferentialGeometry

namespace DifferentialGeometry.Analysis.Spectral

open Parabolic.MaximalRegularity

theorem per_mode_convolution_sq_le_time_mul_integral (lam : ℝ) (hlam : 0 ≤ lam)
    {c : ℝ → ℝ} (hc : Continuous c) {t : ℝ} (ht : 0 ≤ t) :
    (perModeConvolution lam c t) ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, (c s) ^ 2 := by
  set k : ℝ → ℝ := fun s => Real.exp (-(lam * (t - s))) * c s with hk_def
  have hk_cont : Continuous k := by fun_prop
  have hconv_eq : perModeConvolution lam c t = ∫ s in (0 : ℝ)..t, k s := by
    rw [perModeConvolution]
  have hCS : (∫ s in (0 : ℝ)..t, (1 : ℝ) * k s) ^ 2
      ≤ (∫ s in (0 : ℝ)..t, (1 : ℝ)) * ∫ s in (0 : ℝ)..t, (1 : ℝ) * (k s) ^ 2 :=
    weighted_cauchy_schwarz ht continuous_const hk_cont (fun _ _ => zero_le_one)
  simp only [one_mul] at hCS
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hCS
  have hk_sq_le : ∀ s ∈ Set.Icc (0 : ℝ) t, (k s) ^ 2 ≤ (c s) ^ 2 := by
    intro s hs
    have hexp : Real.exp (-(lam * (t - s))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hs.1, hs.2, mul_nonneg hlam (sub_nonneg.mpr hs.2)])
    have hexp_nonneg : 0 ≤ Real.exp (-(lam * (t - s))) := (Real.exp_pos _).le
    rw [hk_def, mul_pow]
    have hsq_le_one : Real.exp (-(lam * (t - s))) ^ 2 ≤ 1 := by
      nlinarith [hexp, hexp_nonneg]
    nlinarith [sq_nonneg (c s), hsq_le_one]
  have hk_sq_int : (∫ s in (0 : ℝ)..t, (k s) ^ 2) ≤ ∫ s in (0 : ℝ)..t, (c s) ^ 2 := by
    refine intervalIntegral.integral_mono_on ht ?_ ?_ ?_
    · exact (hk_cont.pow 2).intervalIntegrable 0 t
    · exact (hc.pow 2).intervalIntegrable 0 t
    · exact hk_sq_le
  calc (perModeConvolution lam c t) ^ 2
      = (∫ s in (0 : ℝ)..t, k s) ^ 2 := by rw [hconv_eq]
    _ ≤ t * ∫ s in (0 : ℝ)..t, (k s) ^ 2 := hCS
    _ ≤ t * ∫ s in (0 : ℝ)..t, (c s) ^ 2 :=
        mul_le_mul_of_nonneg_left hk_sq_int ht

end DifferentialGeometry.Analysis.Spectral

/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.InnerProductSpace.FirmlyNonexpansive
import ReasLib.Analysis.SpecialFunctions.Pow.Weighted
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.PerMode.Endpoint
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeH1Energy
import ReasLib.Topology.DenseRange.Pointwise
import Mathlib.MeasureTheory.Function.ContinuousMapDense

noncomputable section

open Set MeasureTheory Filter intervalIntegral
open scoped Topology ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace MaximalRegularity

open TimeSobolev

section Integrability

variable {T : ℝ}

theorem integrableOn_bdd_mul_timeL2 {k : ℝ → ℝ} (hk : Continuous k)
    (f : timeL2 ℝ T) :
    IntegrableOn (fun s => k s * f s) (Set.Icc (0 : ℝ) T) volume := by
  exact (memLp_of_continuousOn hk.continuousOn).integrable_mul (Lp.memLp f)

theorem intervalIntegrable_exp_mul_timeL2 (lam : ℝ) (f : timeL2 ℝ T) (hT : 0 ≤ T) :
    IntervalIntegrable (fun s => Real.exp (lam * s) * f s) volume 0 T := by
  refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hT]
  exact integrableOn_bdd_mul_timeL2 (by fun_prop) f

theorem intervalIntegrable_kernel_mul_timeL2 (lam t : ℝ) (f : timeL2 ℝ T)
    (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) T) (hb : b ∈ Set.Icc (0 : ℝ) T) :
    IntervalIntegrable (fun s => Real.exp (-(lam * (t - s))) * f s) volume a b := by
  refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
  have hsub : Set.uIcc a b ⊆ Set.Icc (0 : ℝ) T := Set.uIcc_subset_Icc ha hb
  exact (integrableOn_bdd_mul_timeL2 (k := fun s => Real.exp (-(lam * (t - s))))
    (by fun_prop) f).mono_set hsub

theorem continuousOn_exp_primitive_timeL2 (lam : ℝ) (f : timeL2 ℝ T) (hT : 0 ≤ T) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * f s)
      (Set.Icc (0 : ℝ) T) := by
  have h := continuousOn_primitive_interval (a := (0 : ℝ)) (b := T)
    (f := fun s => Real.exp (lam * s) * f s) (μ := volume)
    (by rw [Set.uIcc_of_le hT]; exact integrableOn_bdd_mul_timeL2 (by fun_prop) f)
  rwa [Set.uIcc_of_le hT] at h

end Integrability

section Factoring

variable {T : ℝ}

theorem perModeConvolution_timeL2_factor (lam : ℝ) (f : timeL2 ℝ T) (t : ℝ) :
    perModeConvolution lam (fun s => f s) t
      = Real.exp (-(lam * t)) * ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * f s := by
  exact congrFun (perModeConvolution_factor lam f) t

theorem continuousOn_perModeConvolution_timeL2 (lam : ℝ) (f : timeL2 ℝ T) (hT : 0 ≤ T) :
    ContinuousOn (perModeConvolution lam (fun s => f s)) (Set.Icc (0 : ℝ) T) := by
  rw [perModeConvolution_factor]
  exact (Continuous.continuousOn (by fun_prop)).mul
    (continuousOn_exp_primitive_timeL2 lam f hT)

end Factoring

section LiftedConvergence

variable {T : ℝ}

def perModeConvolutionL2Fun (lam : ℝ) {T : ℝ} (hT : 0 ≤ T) (f : timeL2 ℝ T) :
    timeL2 ℝ T :=
  TimeSobolev.ofContinuousOn (continuousOn_perModeConvolution_timeL2 lam f hT)

theorem perModeConvolutionL2Fun_coeFn (lam : ℝ) (hT : 0 ≤ T) (f : timeL2 ℝ T) :
    perModeConvolutionL2Fun lam hT f =ᵐ[timeMeasure T] perModeConvolution lam (fun s => f s) :=
  TimeSobolev.coeFn_ofContinuousOn _

theorem perModeConvolution_timeL2_congr (lam : ℝ) {f₁ f₂ : ℝ → ℝ}
    (h : f₁ =ᵐ[volume.restrict (Set.Icc (0 : ℝ) T)] f₂)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    perModeConvolution lam f₁ t = perModeConvolution lam f₂ t := by
  have he : (fun s => Real.exp (-(lam * (t - s))) * f₁ s)
      =ᵐ[volume.restrict (Icc 0 T)] fun s => Real.exp (-(lam * (t - s))) * f₂ s :=
    h.mono fun s hs => congrArg (Real.exp (-(lam * (t - s))) * ·) hs
  exact he.intervalIntegral_eq_of_mem_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht

theorem perModeConvolutionL2Fun_ofContinuousOn (lam : ℝ) (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) T)) :
    perModeConvolutionL2Fun lam hT (TimeSobolev.ofContinuousOn hf)
      =ᵐ[timeMeasure T] perModeConvolution lam f := by
  refine (perModeConvolutionL2Fun_coeFn lam hT (TimeSobolev.ofContinuousOn hf)).trans ?_
  have hrep : ((TimeSobolev.ofContinuousOn hf : timeL2 ℝ T) : ℝ → ℝ)
      =ᵐ[timeMeasure T] f := TimeSobolev.coeFn_ofContinuousOn hf
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact perModeConvolution_timeL2_congr lam hrep ht

theorem perModeConvolutionL2Fun_add (lam : ℝ) (hT : 0 ≤ T) (f₁ f₂ : timeL2 ℝ T) :
    perModeConvolutionL2Fun lam hT (f₁ + f₂)
      = perModeConvolutionL2Fun lam hT f₁ + perModeConvolutionL2Fun lam hT f₂ := by
  refine Lp.ext ?_
  have h12 := perModeConvolutionL2Fun_coeFn lam hT (f₁ + f₂)
  have h1 := perModeConvolutionL2Fun_coeFn lam hT f₁
  have h2 := perModeConvolutionL2Fun_coeFn lam hT f₂
  have hadd := Lp.coeFn_add (perModeConvolutionL2Fun lam hT f₁) (perModeConvolutionL2Fun lam hT f₂)
  have hfadd := Lp.coeFn_add f₁ f₂
  filter_upwards [h12, h1, h2, hadd, hfadd, ae_restrict_mem measurableSet_Icc]
    with t ht1 ht2 ht3 htadd htfadd htmem
  rw [ht1, htadd, Pi.add_apply, ht2, ht3]
  have hcongr : perModeConvolution lam (fun s => (f₁ + f₂) s) t
      = perModeConvolution lam (fun s => f₁ s + f₂ s) t :=
    perModeConvolution_timeL2_congr lam
      (h := by filter_upwards [hfadd] with r hr using hr) htmem
  rw [hcongr]
  unfold perModeConvolution
  rw [← intervalIntegral.integral_add
        (intervalIntegrable_kernel_mul_timeL2 lam t f₁ 0 t
          ⟨le_rfl, le_trans htmem.1 htmem.2⟩ htmem)
        (intervalIntegrable_kernel_mul_timeL2 lam t f₂ 0 t
          ⟨le_rfl, le_trans htmem.1 htmem.2⟩ htmem)]
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  ring

theorem perModeConvolutionL2Fun_smul (lam : ℝ) (hT : 0 ≤ T) (c : ℝ) (f : timeL2 ℝ T) :
    perModeConvolutionL2Fun lam hT (c • f) = c • perModeConvolutionL2Fun lam hT f := by
  refine Lp.ext ?_
  have hcf := perModeConvolutionL2Fun_coeFn lam hT (c • f)
  have hf := perModeConvolutionL2Fun_coeFn lam hT f
  have hsmul := Lp.coeFn_smul c (perModeConvolutionL2Fun lam hT f)
  have hfsmul := Lp.coeFn_smul c f
  filter_upwards [hcf, hf, hsmul, hfsmul, ae_restrict_mem measurableSet_Icc]
    with t htcf htf htsmul htfsmul htmem
  rw [htcf, htsmul, Pi.smul_apply, htf, smul_eq_mul]
  have hcongr : perModeConvolution lam (fun s => (c • f) s) t
      = perModeConvolution lam (fun s => c * f s) t :=
    perModeConvolution_timeL2_congr lam
      (by filter_upwards [hfsmul] with r hr using by rw [hr]; rfl) htmem
  rw [hcongr]
  unfold perModeConvolution
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  ring

theorem abs_perModeConvolution_timeL2_le (lam : ℝ) (hlam : 0 ≤ lam) (f : timeL2 ℝ T)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    |perModeConvolution lam (fun s => f s) t| ≤ Real.sqrt T * ‖f‖ := by
  have h := perModeConvolution_endpoint_sq_le_of_memLp lam (Lp.memLp f) ht
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ Real.sqrt T * ‖f‖)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt (ht.1.trans ht.2), TimeSobolev.norm_sq_eq_integral]
  simp only [Real.norm_eq_abs, sq_abs]
  exact h.trans (mul_le_mul_of_nonneg_right ((duhamelKernelSqIntegral_le_t hlam ht.1).trans ht.2)
    (integral_nonneg fun _ => sq_nonneg _))

theorem norm_perModeConvolutionL2Fun_le (lam : ℝ) (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    (f : timeL2 ℝ T) :
    ‖perModeConvolutionL2Fun lam hT f‖ ≤ T * ‖f‖ := by
  have hbound : ‖perModeConvolutionL2Fun lam hT f‖ ≤ Real.sqrt T * (Real.sqrt T * ‖f‖) := by
    rw [perModeConvolutionL2Fun]
    refine TimeSobolev.norm_ofContinuousOn_le_of_bound _ (fun t ht => ?_)
    rw [Real.norm_eq_abs]
    exact abs_perModeConvolution_timeL2_le lam hlam f ht
  rwa [← mul_assoc, Real.mul_self_sqrt hT] at hbound

def perModeConvolutionL2 (lam : ℝ) (hlam : 0 ≤ lam) {T : ℝ} (hT : 0 ≤ T) :
    timeL2 ℝ T →L[ℝ] timeL2 ℝ T :=
  LinearMap.mkContinuous
    { toFun := perModeConvolutionL2Fun lam hT
      map_add' := perModeConvolutionL2Fun_add lam hT
      map_smul' := fun c f => perModeConvolutionL2Fun_smul lam hT c f }
    T
    (fun f => norm_perModeConvolutionL2Fun_le lam hlam hT f)

@[simp] theorem perModeConvolutionL2_apply (lam : ℝ) (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    (f : timeL2 ℝ T) :
    perModeConvolutionL2 lam hlam hT f = perModeConvolutionL2Fun lam hT f := rfl

theorem perModeConvolutionL2_coeFn (lam : ℝ) (hlam : 0 ≤ lam) (hT : 0 ≤ T) (f : timeL2 ℝ T) :
    perModeConvolutionL2 lam hlam hT f =ᵐ[timeMeasure T] perModeConvolution lam (fun s => f s) :=
  perModeConvolutionL2Fun_coeFn lam hT f

end LiftedConvergence

section DensityExtension

variable {T : ℝ}

theorem norm_perModeConvolutionL2_sq_eq (lam : ℝ) (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    (f : timeL2 ℝ T) :
    ‖perModeConvolutionL2 lam hlam hT f‖ ^ 2 =
      ∫ t in Set.Icc (0 : ℝ) T, (perModeConvolution lam (fun s => f s) t) ^ 2 := by
  rw [TimeSobolev.norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [perModeConvolutionL2_coeFn lam hlam hT f] with t ht
  rw [ht, Real.norm_eq_abs, sq_abs]

theorem perModeConvolution_boundedContinuous_eq (lam : ℝ)
    (F : BoundedContinuousFunction ℝ ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    perModeConvolution lam (fun s => (BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ F) s) t
      = perModeConvolution lam F t := by
  refine perModeConvolution_timeL2_congr lam ?_ ht
  exact BoundedContinuousFunction.coeFn_toLp 2 (timeMeasure T) ℝ F

theorem norm_boundedContinuous_toLp_sq_eq (F : BoundedContinuousFunction ℝ ℝ) :
    ‖BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ F‖ ^ 2 =
      ∫ t in Set.Icc (0 : ℝ) T, (F t) ^ 2 := by
  rw [TimeSobolev.norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 (timeMeasure T) ℝ F] with t ht
  rw [ht, Real.norm_eq_abs, sq_abs]

theorem timeL2_le_of_boundedContinuous {T : ℝ} {φ ψ : timeL2 ℝ T → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ)
    (hbc : ∀ F : BoundedContinuousFunction ℝ ℝ,
      φ (BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ F) ≤
        ψ (BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ F))
    (f : timeL2 ℝ T) :
    φ f ≤ ψ f := by
  exact (BoundedContinuousFunction.toLp_denseRange ℝ (timeMeasure T) ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    ).induction_on f (isClosed_le hφ hψ) hbc

theorem perModeConvolutionL2_sq_le (lam : ℝ) (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    (f : timeL2 ℝ T) :
    ‖(lam : ℝ) • perModeConvolutionL2 lam hlam hT f‖ ≤ ‖f‖ := by
  have h := eLpNorm_mul_perModeConvolution_le (by norm_num : (1 : ℝ) ≤ 2) hlam
    (Lp.aestronglyMeasurable f)
  norm_num at h
  rw [Lp.norm_def, Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) h
  filter_upwards [Lp.coeFn_smul lam (perModeConvolutionL2 lam hlam hT f),
    perModeConvolutionL2_coeFn lam hlam hT f] with t ht he
  rw [ht, Pi.smul_apply, he, smul_eq_mul]

theorem lambda_mul_norm_perModeConvolutionL2_le (lam : ℝ) (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    (f : timeL2 ℝ T) :
    lam * ‖perModeConvolutionL2 lam hlam hT f‖ ≤ ‖f‖ := by
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam] using
    perModeConvolutionL2_sq_le lam hlam hT f

theorem one_add_lambda_mul_norm_perModeConvolutionL2_le (lam : ℝ) (hlam : 0 ≤ lam)
    (hT : 0 ≤ T) (f : timeL2 ℝ T) :
    (1 + lam) * ‖perModeConvolutionL2 lam hlam hT f‖ ≤ (1 + T) * ‖f‖ := by
  rw [add_mul, one_mul, add_mul, one_mul, add_comm ‖f‖]
  exact add_le_add (norm_perModeConvolutionL2Fun_le lam hlam hT f)
    (lambda_mul_norm_perModeConvolutionL2_le lam hlam hT f)

theorem sqrt_lambda_mul_norm_perModeConvolutionL2_le (lam : ℝ) (hlam : 0 ≤ lam)
    (hT : 0 ≤ T) (f : timeL2 ℝ T) :
    Real.sqrt lam * ‖perModeConvolutionL2 lam hlam hT f‖ ≤ Real.sqrt T * ‖f‖ := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hlam, Real.sq_sqrt hT]
  simpa only [mul_one, perModeConvolutionL2_apply] using Real.mul_sq_le_of_mul_le hlam (norm_nonneg _)
    (norm_perModeConvolutionL2Fun_le lam hlam hT f)
    (show lam * ‖perModeConvolutionL2 lam hlam hT f‖ ≤ 1 * ‖f‖ from
      (lambda_mul_norm_perModeConvolutionL2_le lam hlam hT f).trans_eq (one_mul _).symm)

/-- Integrate the moving endpoint estimate. This is valid for every nonnegative
terminal time, with a squared factor at most 3T/4 for T ≤ 1. -/
theorem one_add_lambda_mul_norm_perModeConvolutionL2_sq_le (lam : ℝ) (hlam : 0 ≤ lam)
    (hT : 0 ≤ T) (f : timeL2 ℝ T) :
    (1 + lam) * ‖perModeConvolutionL2 lam hlam hT f‖ ^ 2 ≤ heatSmoothingFactor T * ‖f‖ ^ 2 := by
  let v := perModeConvolutionL2 lam hlam hT f
  have hv : Integrable (fun t => ‖v t‖ ^ 2) (timeMeasure T) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hfac : Integrable heatTraceFactor (timeMeasure T) :=
    continuous_heatTraceFactor.continuousOn.integrableOn_Icc
  rw [TimeSobolev.norm_sq_eq_integral, ← MeasureTheory.integral_const_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (integral_heatTraceFactor_le hT) (sq_nonneg _))
  rw [← MeasureTheory.integral_mul_const]
  refine integral_mono_ae (hv.const_mul _) (hfac.mul_const _) ?_
  filter_upwards [perModeConvolutionL2_coeFn lam hlam hT f, ae_restrict_mem (μ := volume)
    measurableSet_Icc] with t ht ht'
  change (1 + lam) * ‖perModeConvolutionL2 lam hlam hT f t‖ ^ 2 ≤ _
  rw [ht, Real.norm_eq_abs, sq_abs]
  exact one_add_lambda_mul_perModeConvolution_sq_le_timeL2 lam hlam f ht'

theorem weighted_perModeConvolutionL2_add_one_le_smoothingFactor (a lam : ℝ) (hlam : 0 ≤ lam)
    (hT : 0 ≤ T) (f : timeL2 ℝ T) :
    (1 + lam) ^ (a + 1) * ‖perModeConvolutionL2 lam hlam hT f‖ ^ 2 ≤
      heatSmoothingFactor T * ((1 + lam) ^ a * ‖f‖ ^ 2) := by
  apply Real.rpow_add_mul_sq_le (by positivity)
  rw [Real.rpow_one]
  exact one_add_lambda_mul_norm_perModeConvolutionL2_sq_le lam hlam hT f

theorem sqrt_one_add_lambda_mul_norm_perModeConvolutionL2_le (lam : ℝ) (hlam : 0 ≤ lam)
    (hT : 0 ≤ T) (f : timeL2 ℝ T) :
    Real.sqrt (1 + lam) * ‖perModeConvolutionL2 lam hlam hT f‖ ≤
      Real.sqrt (T * (1 + T)) * ‖f‖ := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  exact (one_add_lambda_mul_norm_perModeConvolutionL2_sq_le lam hlam hT f).trans
    (mul_le_mul_of_nonneg_right (by linarith [heatSmoothingFactor_le hT, heatSmoothingFactor_nonneg hT]) (sq_nonneg _))

theorem sqrt_mul_one_add_le_two_mul_sqrt (hT : 0 ≤ T) (hT1 : T ≤ 1) :
    Real.sqrt (T * (1 + T)) ≤ 2 * Real.sqrt T := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hT]
  nlinarith

theorem weighted_perModeConvolutionL2_add_one_le (a lam : ℝ) (hlam : 0 ≤ lam)
    (hT : 0 ≤ T) (f : timeL2 ℝ T) :
    (1 + lam) ^ (a + 1) * ‖perModeConvolutionL2 lam hlam hT f‖ ^ 2 ≤
      Real.sqrt (T * (1 + T)) ^ 2 * ((1 + lam) ^ a * ‖f‖ ^ 2) := by
  rw [Real.sq_sqrt (by positivity)]
  exact (weighted_perModeConvolutionL2_add_one_le_smoothingFactor a lam hlam hT f).trans
    (mul_le_mul_of_nonneg_right (by linarith [heatSmoothingFactor_le hT, heatSmoothingFactor_nonneg hT]) (by positivity))

theorem weighted_perModeConvolutionL2_add_two_le (a lam : ℝ) (hlam : 0 ≤ lam)
    (hT : 0 ≤ T) (f : timeL2 ℝ T) :
    (1 + lam) ^ (a + 2) * ‖perModeConvolutionL2 lam hlam hT f‖ ^ 2 ≤
      (1 + T) ^ 2 * ((1 + lam) ^ a * ‖f‖ ^ 2) :=
  Real.rpow_add_two_mul_sq_le (by positivity) a (norm_nonneg _)
    (one_add_lambda_mul_norm_perModeConvolutionL2_le lam hlam hT f)

def perModeConvolutionDerivL2 (lam : ℝ) (hlam : 0 ≤ lam) {T : ℝ} (hT : 0 ≤ T) :
    timeL2 ℝ T →L[ℝ] timeL2 ℝ T :=
  ContinuousLinearMap.id ℝ (timeL2 ℝ T) - (lam : ℝ) • perModeConvolutionL2 lam hlam hT

@[simp] theorem perModeConvolutionDerivL2_apply (lam : ℝ) (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    (f : timeL2 ℝ T) :
    perModeConvolutionDerivL2 lam hlam hT f = f - (lam : ℝ) • perModeConvolutionL2 lam hlam hT f := rfl

theorem perModeConvolutionDerivL2_coeFn (lam : ℝ) (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    (f : timeL2 ℝ T) :
    perModeConvolutionDerivL2 lam hlam hT f =ᵐ[timeMeasure T]
      fun t => f t - lam * perModeConvolution lam (fun s => f s) t := by
  rw [perModeConvolutionDerivL2_apply]
  have hsub := Lp.coeFn_sub f ((lam : ℝ) • perModeConvolutionL2 lam hlam hT f)
  have hsmul := Lp.coeFn_smul (lam : ℝ) (perModeConvolutionL2 lam hlam hT f)
  have hconv := perModeConvolutionL2_coeFn lam hlam hT f
  filter_upwards [hsub, hsmul, hconv] with t ht1 ht2 ht3
  rw [ht1, Pi.sub_apply, ht2, Pi.smul_apply, ht3, smul_eq_mul]

end DensityExtension

section FTC

variable {T : ℝ}

open TimeSobolev.timeH1

theorem continuous_timeH1_mk_zero :
    Continuous (fun v : timeL2 ℝ T => TimeSobolev.timeH1.mk (0 : ℝ) v) := by
  have heq : (fun v : timeL2 ℝ T => TimeSobolev.timeH1.mk (0 : ℝ) v)
      = fun v => (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (timeL2 ℝ T)).symm
          (0, v) := by
    funext v; rfl
  rw [heq]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (timeL2 ℝ T)).symm.continuous.comp
    (continuous_const.prodMk continuous_id)

theorem continuous_toFunL2_mk_zero_deriv (lam : ℝ) (hlam : 0 ≤ lam) (hT : 0 ≤ T) :
    Continuous (fun f : timeL2 ℝ T => TimeSobolev.timeH1.toFunL2
      (TimeSobolev.timeH1.mk (0 : ℝ) (perModeConvolutionDerivL2 lam hlam hT f))) := by
  have hcomp : (fun f : timeL2 ℝ T => TimeSobolev.timeH1.toFunL2
        (TimeSobolev.timeH1.mk (0 : ℝ) (perModeConvolutionDerivL2 lam hlam hT f)))
      = (fun u => TimeSobolev.timeH1.toTimeL2 ℝ T u) ∘
          (fun v => TimeSobolev.timeH1.mk (0 : ℝ) v) ∘
          (fun f => perModeConvolutionDerivL2 lam hlam hT f) := by
    funext f; rw [Function.comp_apply, Function.comp_apply,
      TimeSobolev.timeH1.toTimeL2_apply]
  rw [hcomp]
  exact (TimeSobolev.timeH1.toTimeL2 ℝ T).continuous.comp
    (continuous_timeH1_mk_zero.comp (perModeConvolutionDerivL2 lam hlam hT).continuous)

theorem perModeConvolution_eq_integral_deriv (lam : ℝ) (F : BoundedContinuousFunction ℝ ℝ)
    (t : ℝ) :
    perModeConvolution lam (fun s => F s) t
      = ∫ s in (0 : ℝ)..t, (F s - lam * perModeConvolution lam (fun s => F s) s) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (perModeConvolution lam (fun s => F s))
        (F s - lam * perModeConvolution lam (fun s => F s) s) s :=
    fun s _ => perModeConvolution_hasDerivAt lam F.continuous s
  have hint : IntervalIntegrable
      (fun s => F s - lam * perModeConvolution lam (fun s => F s) s) volume 0 t :=
    (continuous_perModeConvolution_deriv lam F.continuous).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    perModeConvolution_zero_left, sub_zero]

theorem perModeConvolutionL2_eq_toFunL2_boundedContinuous (lam : ℝ) (hlam : 0 ≤ lam)
    (hT : 0 ≤ T) (F : BoundedContinuousFunction ℝ ℝ) :
    perModeConvolutionL2 lam hlam hT
        (BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ F) =
      TimeSobolev.timeH1.toFunL2 (TimeSobolev.timeH1.mk (0 : ℝ)
        (perModeConvolutionDerivL2 lam hlam hT
          (BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ F))) := by
  set Ffun : timeL2 ℝ T := BoundedContinuousFunction.toLp 2 (timeMeasure T) ℝ F
  refine Lp.ext ?_
  have hlhs := perModeConvolutionL2_coeFn lam hlam hT Ffun
  set v : timeL2 ℝ T := perModeConvolutionDerivL2 lam hlam hT Ffun with hv_def
  have hrhs : ⇑(TimeSobolev.timeH1.toFunL2 (TimeSobolev.timeH1.mk (0 : ℝ) v))
      =ᵐ[timeMeasure T] (TimeSobolev.timeH1.mk (0 : ℝ) v).toFun :=
    TimeSobolev.coeFn_ofContinuousOn _
  have hvcoe := perModeConvolutionDerivL2_coeFn lam hlam hT Ffun
  have hFcoe := BoundedContinuousFunction.coeFn_toLp 2 (timeMeasure T) ℝ F
  filter_upwards [hlhs, hrhs, ae_restrict_mem measurableSet_Icc]
    with t ht hrt htmem
  rw [ht, hrt, TimeSobolev.timeH1.toFun_apply, TimeSobolev.timeH1.initial_mk, zero_add]
  have he : ⇑v =ᵐ[timeMeasure T] fun s => F s - lam * perModeConvolution lam F s := by
    filter_upwards [hvcoe, hFcoe, ae_restrict_mem measurableSet_Icc] with s hs hF hm
    rw [hs, hF, perModeConvolution_boundedContinuous_eq lam F hm]
  rw [TimeSobolev.timeH1.deriv_mk, he.intervalIntegral_eq_of_mem_Icc ⟨le_rfl, hT⟩ htmem,
    ← perModeConvolution_eq_integral_deriv lam F, perModeConvolution_boundedContinuous_eq lam F htmem]

theorem perModeConvolutionL2_eq_toFunL2 (lam : ℝ) (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    (f : timeL2 ℝ T) :
    perModeConvolutionL2 lam hlam hT f =
      TimeSobolev.timeH1.toFunL2
        (TimeSobolev.timeH1.mk (0 : ℝ) (perModeConvolutionDerivL2 lam hlam hT f)) := by
  exact (BoundedContinuousFunction.toLp_denseRange ℝ (timeMeasure T) ℝ
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).eq
    (perModeConvolutionL2_eq_toFunL2_boundedContinuous lam hlam hT)
    (perModeConvolutionL2 lam hlam hT).continuous
    (continuous_toFunL2_mk_zero_deriv lam hlam hT) f

theorem perModeConvolution_eq_toFun (lam : ℝ) (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    (f : timeL2 ℝ T) :
    EqOn (perModeConvolution lam f)
      (timeH1.mk (0 : ℝ) (perModeConvolutionDerivL2 lam hlam hT f)).toFun (Icc 0 T) := by
  rcases hT.eq_or_lt with rfl | ht
  · intro t ht
    rw [Icc_self, mem_singleton_iff] at ht
    rw [ht, perModeConvolution_zero_left, timeH1.toFun_zero, timeH1.initial_mk]
  · have h := perModeConvolutionL2_coeFn lam hlam hT f
    rw [perModeConvolutionL2_eq_toFunL2] at h
    exact Measure.eqOn_Icc_of_ae_eq volume ht.ne
      (h.symm.trans (TimeSobolev.coeFn_ofContinuousOn _))
      (continuousOn_perModeConvolution_timeL2 lam f hT) (timeH1.continuousOn_toFun _)

/-- The full energy identity, including the final trace, for arbitrary L² input. -/
theorem perModeConvolutionL2_energy (lam : ℝ) (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    (f : timeL2 ℝ T) :
    ‖f‖ ^ 2 = ‖perModeConvolutionDerivL2 lam hlam hT f‖ ^ 2 +
      ‖lam • perModeConvolutionL2 lam hlam hT f‖ ^ 2 + lam * (perModeConvolution lam f T) ^ 2 := by
  have h := (timeH1.mk (0 : ℝ) (perModeConvolutionDerivL2 lam hlam hT f)
    ).norm_deriv_add_smul_sq hT lam
  rw [timeH1.initial_mk, timeH1.deriv_mk, ← perModeConvolutionL2_eq_toFunL2,
    ← perModeConvolution_eq_toFun lam hlam hT f ⟨hT, le_rfl⟩, norm_zero, zero_pow (by decide : 2 ≠ 0),
    sub_zero, Real.norm_eq_abs, sq_abs] at h
  simpa only [perModeConvolutionDerivL2_apply, sub_add_cancel] using h

/-- The energy identity controls both the derivative and the diffusion
term, even on differences of two forcings. -/
theorem firmlyNonexpansive_perModeConvolutionDerivL2 (lam : ℝ)
    (hlam : 0 ≤ lam) (hT : 0 ≤ T) :
    SubtypeFirmness.FirmlyNonexpansive (perModeConvolutionDerivL2 lam hlam hT) := by
  refine SubtypeFirmness.firmlyNonexpansive_iff_norm_sq_add_residual_le.mpr fun f g => ?_
  rw [← map_sub, perModeConvolutionDerivL2_apply, sub_sub_cancel]
  exact (le_add_of_nonneg_right (mul_nonneg hlam (sq_nonneg _))).trans_eq
    (perModeConvolutionL2_energy lam hlam hT (f - g)).symm

theorem norm_perModeConvolutionDerivL2_le (lam : ℝ) (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    (f : timeL2 ℝ T) :
    ‖perModeConvolutionDerivL2 lam hlam hT f‖ ≤ ‖f‖ := by
  exact (firmlyNonexpansive_perModeConvolutionDerivL2 lam hlam hT).norm_le (map_zero _) f

theorem perModeConvolutionDerivL2_sq_le (lam : ℝ) (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    (f : timeL2 ℝ T) :
    ‖perModeConvolutionDerivL2 lam hlam hT f‖ ≤ 2 * ‖f‖ := by
  exact (norm_perModeConvolutionDerivL2_le lam hlam hT f).trans
    (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))

end FTC

end MaximalRegularity
end Parabolic
end Analysis
end DifferentialGeometry

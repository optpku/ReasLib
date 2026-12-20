/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Convex.HermiteHadamard
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.PerMode.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section

open Set MeasureTheory Filter intervalIntegral
open scoped Topology ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace MaximalRegularity

/-- Squared norm bound for the trace of a heat solution with L² forcing,
or equivalently for the homogeneous extension of an initial value. -/
def heatTraceFactor (t : ℝ) : ℝ := max t ((1 + t) / 2)

theorem heatTraceFactor_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ heatTraceFactor t :=
  ht.trans (le_max_left _ _)

theorem heatTraceFactor_mono : Monotone heatTraceFactor :=
  fun _ _ h => max_le_max h (by linarith)

theorem heatTraceFactor_le_add_half {t : ℝ} (ht : 0 ≤ t) : heatTraceFactor t ≤ t + 1 / 2 :=
  max_le (by linarith) (by linarith)

theorem heatTraceFactor_of_le_one {t : ℝ} (ht : t ≤ 1) : heatTraceFactor t = (1 + t) / 2 :=
  max_eq_right (by linarith)

theorem heatTraceFactor_of_one_le {t : ℝ} (ht : 1 ≤ t) : heatTraceFactor t = t :=
  max_eq_left (by linarith)

theorem continuous_heatTraceFactor : Continuous heatTraceFactor := by
  unfold heatTraceFactor
  fun_prop

theorem convexOn_heatTraceFactor (s : Set ℝ) (hs : Convex ℝ s) :
    ConvexOn ℝ s heatTraceFactor := by
  have hi := convexOn_id hs
  have ha := ((convexOn_const (1 : ℝ) hs).add hi).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have he : heatTraceFactor = id ⊔ (fun t : ℝ => (1 / 2 : ℝ) • (1 + id t)) := by
    funext t
    change max t ((1 + t) / 2) = max t (1 / 2 * (1 + t))
    congr 1
    ring
  rw [he]
  exact hi.sup ha

/-- Integrating the trace bound controls the one-order smoothing estimate. -/
def heatSmoothingFactor (T : ℝ) : ℝ := T * ((1 / 2 + heatTraceFactor T) / 2)

theorem heatSmoothingFactor_nonneg {T : ℝ} (hT : 0 ≤ T) : 0 ≤ heatSmoothingFactor T := by
  unfold heatSmoothingFactor
  have := heatTraceFactor_nonneg hT
  positivity

theorem heatSmoothingFactor_le {T : ℝ} (hT : 0 ≤ T) :
    heatSmoothingFactor T ≤ T * (1 + T) / 2 := by
  rw [heatSmoothingFactor, mul_div_assoc']
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith [heatTraceFactor_le_add_half hT]) hT) zero_le_two

theorem heatSmoothingFactor_of_le_one {T : ℝ} (hT : T ≤ 1) :
    heatSmoothingFactor T = T * (2 + T) / 4 := by
  rw [heatSmoothingFactor, heatTraceFactor_of_le_one hT]
  ring

theorem integral_heatTraceFactor_le {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in Icc 0 T, heatTraceFactor t) ≤ heatSmoothingFactor T := by
  have h := ((convexOn_heatTraceFactor _ (convex_Icc _ _)).hermiteHadamard hT
    (continuous_heatTraceFactor.intervalIntegrable _ _)).2
  rw [heatTraceFactor_of_le_one zero_le_one, add_zero, sub_zero] at h
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  exact h

def duhamelKernelSqIntegral (lam t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.exp (-(2 * lam * (t - s)))

theorem duhamelKernelSqIntegral_eq (lam t : ℝ) :
    duhamelKernelSqIntegral lam t = ∫ s in (0 : ℝ)..t, Real.exp (-(2 * lam * s)) := by
  simpa only [sub_self, sub_zero] using! intervalIntegral.integral_comp_sub_left
    (a := 0) (b := t) (fun s => Real.exp (-(2 * lam * s))) t

theorem two_lambda_mul_duhamelKernelSqIntegral (lam t : ℝ) :
    (2 * lam) * duhamelKernelSqIntegral lam t = 1 - Real.exp (-(2 * lam * t)) := by
  unfold duhamelKernelSqIntegral
  rw [← intervalIntegral.integral_const_mul]
  exact kernelIntegral_space (2 * lam) t

theorem duhamelKernelSqIntegral_nonneg {lam t : ℝ} (ht : 0 ≤ t) :
    0 ≤ duhamelKernelSqIntegral lam t := by
  unfold duhamelKernelSqIntegral
  exact intervalIntegral.integral_nonneg ht (fun s _ => (Real.exp_pos _).le)

theorem duhamelKernelSqIntegral_le_t {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    duhamelKernelSqIntegral lam t ≤ t := by
  unfold duhamelKernelSqIntegral
  calc ∫ s in (0 : ℝ)..t, Real.exp (-(2 * lam * (t - s)))
      ≤ ∫ _s in (0 : ℝ)..t, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on ht
          (Continuous.intervalIntegrable (by fun_prop) 0 t)
          intervalIntegrable_const (fun s hs => ?_)
        refine Real.exp_le_one_iff.mpr ?_
        have : 0 ≤ 2 * lam * (t - s) := by nlinarith [hs.1, hs.2]
        linarith
    _ = t := by simp

theorem one_add_lambda_mul_duhamelKernelSqIntegral_le {lam t : ℝ}
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    (1 + lam) * duhamelKernelSqIntegral lam t ≤ heatTraceFactor t := by
  rw [duhamelKernelSqIntegral_eq]
  simpa only [one_mul, heatTraceFactor] using add_mul_integral_exp_neg_le hlam zero_le_one ht

theorem one_add_lambda_mul_duhamel_kernel_sq_integral_le {lam t : ℝ}
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    (1 + lam) * duhamelKernelSqIntegral lam t ≤ t + 1 / 2 := by
  exact (one_add_lambda_mul_duhamelKernelSqIntegral_le hlam ht).trans
    (heatTraceFactor_le_add_half ht)

variable {f : ℝ → ℝ}

/-- Endpoint control for arbitrary L² input on a possibly longer interval. -/
theorem perModeConvolution_endpoint_sq_le_of_memLp (lam : ℝ) {T t : ℝ}
    (hf : MemLp f 2 (TimeSobolev.timeMeasure T)) (ht : t ∈ Icc 0 T) :
    (perModeConvolution lam f t) ^ 2 ≤
      duhamelKernelSqIntegral lam t * ∫ s, f s ^ 2 ∂TimeSobolev.timeMeasure T := by
  have hμ : volume.restrict (Icc 0 t) ≤ TimeSobolev.timeMeasure T :=
    Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (integral_mono_measure hμ (Eventually.of_forall fun _ => sq_nonneg _) hf.integrable_sq)
    (duhamelKernelSqIntegral_nonneg ht.1))
  simp only [duhamelKernelSqIntegral, perModeConvolution,
    intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
  rw [← sq_abs, ← Real.norm_eq_abs]
  refine norm_integral_sq_le_integral_mul
    (ContinuousOn.integrableOn_Icc (by fun_prop)) (hf.integrable_sq.mono_measure hμ)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (Eventually.of_forall fun _ => sq_nonneg _) ?_
  refine Eventually.of_forall fun s => le_of_eq ?_
  rw [Real.norm_eq_abs, sq_abs, mul_pow, ← Real.exp_nat_mul]
  push_cast
  ring_nf

theorem one_add_lambda_mul_perModeConvolution_sq_le_of_memLp (lam : ℝ) {T t : ℝ}
    (hlam : 0 ≤ lam) (hf : MemLp f 2 (TimeSobolev.timeMeasure T)) (ht : t ∈ Icc 0 T) :
    (1 + lam) * (perModeConvolution lam f t) ^ 2 ≤
      heatTraceFactor t * ∫ s, f s ^ 2 ∂TimeSobolev.timeMeasure T := by
  refine (mul_le_mul_of_nonneg_left (perModeConvolution_endpoint_sq_le_of_memLp lam hf ht)
    (by positivity : 0 ≤ 1 + lam)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (one_add_lambda_mul_duhamelKernelSqIntegral_le hlam ht.1)
    (integral_nonneg fun _ => sq_nonneg _)

open TimeSobolev in
theorem one_add_lambda_mul_perModeConvolution_sq_le_timeL2 (lam : ℝ) {T t : ℝ}
    (hlam : 0 ≤ lam) (f : timeL2 ℝ T) (ht : t ∈ Icc 0 T) :
    (1 + lam) * (perModeConvolution lam f t) ^ 2 ≤ heatTraceFactor t * ‖f‖ ^ 2 := by
  rw [TimeSobolev.norm_sq_eq_integral]
  simp only [Real.norm_eq_abs, sq_abs]
  exact one_add_lambda_mul_perModeConvolution_sq_le_of_memLp lam hlam (Lp.memLp f) ht

theorem perModeConvolution_endpoint_sq_le (lam : ℝ) (hf : Continuous f) {t : ℝ}
    (ht : 0 ≤ t) :
    (perModeConvolution lam f t) ^ 2
      ≤ duhamelKernelSqIntegral lam t * ∫ s in (0 : ℝ)..t, f s ^ 2 := by
  rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
  exact perModeConvolution_endpoint_sq_le_of_memLp lam
    (TimeSobolev.memLp_of_continuousOn hf.continuousOn) ⟨ht, le_rfl⟩

theorem one_add_lambda_mul_perModeConvolution_endpoint_sq_le (lam : ℝ)
    (hlam : 0 ≤ lam) (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t) :
    (1 + lam) * (perModeConvolution lam f t) ^ 2
      ≤ (t + 1 / 2) * ∫ s in (0 : ℝ)..t, f s ^ 2 := by
  rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
  refine (one_add_lambda_mul_perModeConvolution_sq_le_of_memLp lam hlam
    (TimeSobolev.memLp_of_continuousOn hf.continuousOn) ⟨ht, le_rfl⟩).trans ?_
  exact mul_le_mul_of_nonneg_right (heatTraceFactor_le_add_half ht)
    (integral_nonneg fun _ => sq_nonneg _)

end MaximalRegularity
end Parabolic
end Analysis
end DifferentialGeometry

end

/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.PerMode.Endpoint
import ReasLib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuous
import ReasLib.Analysis.SpecialFunctions.ExponentialIntegrals
import ReasLib.Analysis.SpecialFunctions.Pow.Weighted
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.L2

/-! # A single homogeneous heat mode

For any normed target, the exponential profile has an exact energy identity.
It yields both the short-time and trace estimates, including the zero eigenvalue.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

open TimeSobolev

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {T lam : ℝ}

/-- The L² trajectory of one heat mode. -/
def heatMode (T lam : ℝ) (v : X) : timeL2 X T :=
  ofContinuousOn (f := fun t => Real.exp (-lam * t) • v) (by fun_prop)

/-- The derivative of the same trajectory. -/
def heatModeDeriv (T lam : ℝ) (v : X) : timeL2 X T :=
  ofContinuousOn (f := fun t => -lam • (Real.exp (-lam * t) • v)) (by fun_prop)

theorem heatMode_ae (T lam : ℝ) (v : X) :
    ⇑(heatMode T lam v) =ᵐ[timeMeasure T] fun t => Real.exp (-lam * t) • v :=
  coeFn_ofContinuousOn _

theorem heatModeDeriv_ae (T lam : ℝ) (v : X) :
    ⇑(heatModeDeriv T lam v) =ᵐ[timeMeasure T] fun t => -lam • (Real.exp (-lam * t) • v) :=
  coeFn_ofContinuousOn _

theorem heatModeDeriv_eq_smul (T lam : ℝ) (v : X) :
    heatModeDeriv T lam v = -lam • heatMode T lam v := by
  refine Lp.ext ?_
  filter_upwards [heatMode_ae T lam v, heatModeDeriv_ae T lam v,
    Lp.coeFn_smul (-lam) (heatMode T lam v)] with t ht ht' he
  rw [ht', he, Pi.smul_apply, ht]

theorem heatMode_norm_sq (T lam : ℝ) (v : X) :
    ‖heatMode T lam v‖ ^ 2 =
      ∫ t in Icc (0 : ℝ) T, Real.exp (-(2 * lam * t)) * ‖v‖ ^ 2 := by
  rw [TimeSobolev.norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [heatMode_ae T lam v] with t ht
  rw [ht, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, pow_two, ← Real.exp_add]
  congr 2
  ring

/-- The L² norm of the homogeneous solution is controlled by the very same kernel
as evaluation of the inhomogeneous solution at the opposite endpoint. -/
theorem heatMode_norm_sq_eq_kernel (hT : 0 ≤ T) (lam : ℝ) (v : X) :
    ‖heatMode T lam v‖ ^ 2 = duhamelKernelSqIntegral lam T * ‖v‖ ^ 2 := by
  rw [heatMode_norm_sq, integral_mul_const, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT, duhamelKernelSqIntegral_eq]

theorem heatMode_norm_sq_le (hT : 0 ≤ T) (hlam : 0 ≤ lam) (v : X) :
    ‖heatMode T lam v‖ ^ 2 ≤ T * ‖v‖ ^ 2 := by
  rw [heatMode_norm_sq_eq_kernel hT]
  exact mul_le_mul_of_nonneg_right (duhamelKernelSqIntegral_le_t hlam hT) (sq_nonneg _)

/-- Exact energy balance. This identity includes lam = 0 and T = 0. -/
theorem heatMode_energy (hT : 0 ≤ T) (lam : ℝ) (v : X) :
    2 * lam * ‖heatMode T lam v‖ ^ 2 + ‖Real.exp (-lam * T) • v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [heatMode_norm_sq_eq_kernel hT, ← mul_assoc, two_lambda_mul_duhamelKernelSqIntegral,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, pow_two (Real.exp _), ← Real.exp_add,
    show -lam * T + -lam * T = -(2 * lam * T) by ring]
  ring

theorem mul_heatMode_norm_sq_le (hT : 0 ≤ T) (lam : ℝ) (v : X) :
    lam * ‖heatMode T lam v‖ ^ 2 ≤ 1 / 2 * ‖v‖ ^ 2 := by
  linarith only [heatMode_energy hT lam v, sq_nonneg ‖Real.exp (-lam * T) • v‖]

theorem heatModeDeriv_norm_sq (T lam : ℝ) (v : X) :
    ‖heatModeDeriv T lam v‖ ^ 2 = lam ^ 2 * ‖heatMode T lam v‖ ^ 2 := by
  rw [heatModeDeriv_eq_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq]

/-- Smoothing by one spatial order in L² time. -/
theorem heatMode_weighted_norm_sq_le_traceFactor (hT : 0 ≤ T) (hlam : 0 ≤ lam)
    (a : ℝ) (v : X) :
    (1 + lam) ^ (a + 1) * ‖heatMode T lam v‖ ^ 2 ≤
      heatTraceFactor T * ((1 + lam) ^ a * ‖v‖ ^ 2) := by
  apply Real.rpow_add_mul_sq_le (by positivity)
  rw [Real.rpow_one, heatMode_norm_sq_eq_kernel hT, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (one_add_lambda_mul_duhamelKernelSqIntegral_le hlam hT)
    (sq_nonneg _)

theorem heatMode_weighted_norm_sq_le (hT : 0 ≤ T) (hlam : 0 ≤ lam) (a : ℝ) (v : X) :
    (1 + lam) ^ (a + 1) * ‖heatMode T lam v‖ ^ 2 ≤
      (T + 1 / 2) * ((1 + lam) ^ a * ‖v‖ ^ 2) := by
  exact (heatMode_weighted_norm_sq_le_traceFactor hT hlam a v).trans
    (mul_le_mul_of_nonneg_right (heatTraceFactor_le_add_half hT) (by positivity))

/-- Time derivative at the lower scale, controlled by the initial trace. -/
theorem heatModeDeriv_weighted_norm_sq_le (hT : 0 ≤ T) (hlam : 0 ≤ lam) (a : ℝ) (v : X) :
    (1 + lam) ^ a * ‖heatModeDeriv T lam v‖ ^ 2 ≤
      1 / 2 * ((1 + lam) ^ (a + 1) * ‖v‖ ^ 2) := by
  rw [heatModeDeriv_norm_sq, sq lam, mul_assoc lam, Real.rpow_add (by positivity : 0 < 1 + lam),
    Real.rpow_one, mul_assoc, mul_left_comm (1 / 2), mul_left_comm (1 / 2)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (le_add_of_nonneg_left zero_le_one) (mul_heatMode_norm_sq_le hT lam v)
      (by positivity) (by positivity)) (by positivity)

/-- With one extra spatial derivative of initial data the estimate vanishes linearly in T. -/
theorem heatModeDeriv_weighted_norm_sq_le_time (hT : 0 ≤ T) (hlam : 0 ≤ lam) (a : ℝ) (v : X) :
    (1 + lam) ^ a * ‖heatModeDeriv T lam v‖ ^ 2 ≤
      T * ((1 + lam) ^ (a + 2) * ‖v‖ ^ 2) := by
  rw [heatModeDeriv_norm_sq, Real.rpow_add (by positivity : 0 < 1 + lam),
    Real.rpow_two, mul_assoc, mul_left_comm T, mul_left_comm T]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_left₀ hlam (le_add_of_nonneg_left zero_le_one) _)
      (heatMode_norm_sq_le hT hlam v) (by positivity) (by positivity)) (by positivity)

theorem heatModeDeriv_integral [CompleteSpace X] (lam : ℝ) (v : X)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in (0 : ℝ)..t, heatModeDeriv T lam v s) = Real.exp (-lam * t) • v - v := by
  rw [(heatModeDeriv_ae T lam v).intervalIntegral_eq_of_mem_Icc
    (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, ht.1.trans ht.2⟩) ht]
  simp_rw [smul_smul]
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_mul_exp_mul]
  simp [sub_smul]

theorem heatMode_eq_initial_add_integral [CompleteSpace X] (T lam : ℝ) (v : X) :
    ⇑(heatMode T lam v) =ᵐ[timeMeasure T]
      fun t => v + ∫ s in (0 : ℝ)..t, heatModeDeriv T lam v s := by
  filter_upwards [heatMode_ae T lam v, ae_restrict_mem (μ := volume) measurableSet_Icc]
    with t he ht
  rw [he, heatModeDeriv_integral lam v ht, add_sub_cancel]

end DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

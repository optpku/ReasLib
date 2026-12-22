/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Basic.Real.Sign

/-!
# One-sided exponential kernels

Reflecting the argument reverses the half-line without changing the
positive decay parameter. Both orientations include the endpoint.
-/

@[expose] public section
noncomputable section

open Real MeasureTheory Set

namespace ExponentialKernel

/-- Right-continuous truncated exponential. -/
def truncated (ν x : ℝ) : ℝ := if 0 ≤ x then Real.exp (-ν * x) else 0

@[simp] theorem truncated_zero (ν : ℝ) : truncated ν 0 = 1 := by simp [truncated]

theorem truncated_nonneg (ν x : ℝ) : 0 ≤ truncated ν x :=
  by unfold truncated; split <;> positivity

theorem truncated_abs_sign (c y : ℝ) :
    truncated |c| (Real.sign c * y) = if 0 ≤ c * y then Real.exp (-c * y) else 0 := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · simp [truncated, abs_of_neg hc, Real.sign_of_neg hc, mul_nonneg_iff, hc.le, hc.not_ge]
  · simp [truncated]
  · simp [truncated, abs_of_pos hc, Real.sign_of_pos hc, mul_nonneg_iff_of_pos_left hc]

theorem integrable_truncated {ν : ℝ} (hν : 0 < ν) : Integrable (truncated ν) := by
  have he : truncated ν = (Ici (0 : ℝ)).indicator (fun y ↦ Real.exp (-ν * y)) := by
    ext y
    simp [truncated, Set.indicator]
  rw [he, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_exp_mul_Ioi (by linarith : -ν < 0) 0

theorem integrable_truncated_abs_sign {c : ℝ} (hc : c ≠ 0) :
    Integrable (fun y ↦ truncated |c| (Real.sign c * y)) := by
  have h := integrable_truncated (abs_pos.mpr hc)
  rcases hc.lt_or_gt with hc | hc
  · simpa only [Real.sign_of_neg hc, neg_one_mul] using h.comp_neg
  · simpa only [Real.sign_of_pos hc, one_mul] using h

/-- The endpoint has zero mass, even when the two half-lines touch. -/
theorem integral_truncated_abs_sign_Iic {c b : ℝ} (hc : c ≠ 0) (hb : b ≤ 0) :
    ∫ y in Iic b, truncated |c| (Real.sign c * y) =
      if c < 0 then Real.exp (-c * b) / (-c) else 0 := by
  rcases hc.lt_or_gt with hc | hc
  · rw [ite_eq_left hc, ← integral_exp_mul_Iic (a := -c) (by linarith) b]
    refine setIntegral_congr_fun measurableSet_Iic (fun y hy ↦ ?_)
    rw [truncated_abs_sign, ite_eq_left (mul_nonneg_of_nonpos_of_nonpos hc.le (hy.trans hb))]
  · rw [ite_eq_right hc.not_gt, integral_Iic_eq_integral_Iio]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
    rw [truncated_abs_sign, ite_eq_right (not_le.mpr
      (mul_neg_of_pos_of_neg hc ((mem_Iio.mp hy).trans_le hb)))]
    rfl

/-- The real part of the shifted Fourier variable depends only on the height of `z`. -/
theorem w_re (ν : ℝ) (z : ℂ) : (-2 * π * Complex.I * z + ν).re = 2 * π * z.im + ν := by
  simp

end ExponentialKernel

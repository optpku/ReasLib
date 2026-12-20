/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.IntegralCharFun

/-!
# Fourier integration over intervals

The same exponential integral computes the symmetric cutoff in Fourier
inversion and the Fourier transform of a box.
-/

public section

open Real Complex Set MeasureTheory
open scoped FourierTransform

namespace FourierTransform

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem fourier_indicator_eq_integral_fourierChar {s : Set ℝ} (hs : MeasurableSet s)
    (f : ℝ → E) (ξ : ℝ) :
    𝓕 (s.indicator f) ξ = ∫ t in s, (𝐞 (-ξ * t) : ℂ) • f t := by
  rw [fourier_real_eq_integral_exp_smul, ← integral_indicator hs]
  simp only [Set.indicator_smul, Real.fourierChar_apply]
  congr with t
  ring_nf

theorem integral_exp_mul_I_scaled (a T : ℝ) :
    (∫ t in (-T)..T, Complex.exp (((t * a : ℝ) : ℂ) * I)) =
      (↑(2 * T * Real.sinc (T * a)) : ℂ) := by
  by_cases ha : a = 0
  · simp [ha]; ring
  rw [intervalIntegral.integral_comp_mul_right (fun v : ℝ ↦ Complex.exp (v * I)) ha,
    neg_mul, integral_exp_mul_I_eq_sinc, Complex.real_smul]
  push_cast
  field_simp [ofReal_ne_zero.mpr ha]

/-- The transform of a symmetric interval, including frequency zero. -/
theorem fourier_Icc_const [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T) (z : E) (x : ℝ) :
    𝓕 ((Icc (-T) T).indicator (fun _ ↦ z)) x = (↑(2 * T * Real.sinc (2 * π * T * x)) : ℂ) • z := by
  rw [fourier_indicator_eq_integral_fourierChar measurableSet_Icc, integral_smul_const,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self hT)]
  have h (t : ℝ) : (𝐞 (-x * t) : ℂ) = Complex.exp (↑(t * (-2 * π * x)) * I) := by
    rw [Real.fourierChar_apply]
    ring_nf
  simp_rw [h]
  rw [integral_exp_mul_I_scaled, show T * (-2 * π * x) = -(2 * π * T * x) by ring, sinc_neg]

end FourierTransform

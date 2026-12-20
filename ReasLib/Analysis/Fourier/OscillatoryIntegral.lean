/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Integral.IntervalIntegral.Monotone
public import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The first derivative test for oscillatory integrals

Write the amplitude as the product of a weight and the phase derivative.
This formulation also works at stationary points when the amplitude
vanishes to the required order. Both the exact boundary term and the
monotone estimate use the same primitive of the differentiated character.
-/

public section
open Real Complex MeasureTheory Set
open scoped FourierTransform

variable {a b : ℝ} {φ d g g' : ℝ → ℝ}

theorem HasDerivAt.fourierChar {t u : ℝ} (h : HasDerivAt φ u t) :
    HasDerivAt (fun x ↦ (𝐞 (φ x) : ℂ)) (2 * π * I * u * 𝐞 (φ t)) t := by
  simp_rw [Real.fourierChar_apply]
  convert ((h.const_mul (2 * π)).ofReal_comp.mul_const I).cexp using 1
  push_cast
  ring

namespace FourierTransform

private theorem continuousOn_char (hc : ContinuousOn φ (Icc a b)) :
    ContinuousOn (fun x ↦ (𝐞 (φ x) : ℂ)) (Icc a b) :=
  continuous_subtype_val.comp_continuousOn (continuous_fourierChar.comp_continuousOn hc)

private theorem primitive (hd : ∀ x ∈ Ioo a b, HasDerivAt φ (d x) x) :
    ∀ x ∈ Ioo a b, HasDerivAt (fun t ↦ (𝐞 (φ t) : ℂ) / (2 * π * I))
      (d x • (𝐞 (φ x) : ℂ)) x := by
  intro x hx
  convert (hd x hx).fourierChar.div_const (2 * π * I) using 1
  rw [Complex.real_smul]
  field_simp

/-- First derivative test for a signed amplitude. It suffices that the
derivative be integrable and the weight have decreasing absolute value. -/
theorem norm_integral_mul_fourierChar_le (hab : a ≤ b)
    (hc : ContinuousOn φ (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt φ (d x) x)
    (hi : IntervalIntegrable d volume a b)
    (hg : ContinuousOn g (Icc a b)) (hm : AntitoneOn (fun t ↦ |g t|) (Icc a b)) :
    ‖∫ t in Icc a b, (↑(g t * d t) : ℂ) * 𝐞 (φ t)‖ ≤ |g a| / π := by
  have hχ := continuousOn_char hc
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, div_eq_mul_one_div]
  simp_rw [← Complex.real_smul, mul_smul]
  apply intervalIntegral.norm_integral_smul_le_of_hasDerivAt hab hg hm
    (hχ.div_const _) (primitive hd) (hi.smul_continuousOn (by rwa [uIcc_of_le hab]))
  intro t _
  rw [← sub_div, norm_div, norm_mul, norm_I, mul_one, norm_mul, Complex.norm_ofNat, norm_real,
    Real.norm_eq_abs, abs_of_pos pi_pos]
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans ?_
  rw [Circle.norm_coe, Circle.norm_coe]
  exact le_of_eq (by ring)

/-- A single integration by parts for the same phase and weight. -/
theorem integral_mul_fourierChar_eq_sub (hab : a ≤ b)
    (hc : ContinuousOn φ (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt φ (d x) x)
    (hi : IntervalIntegrable d volume a b)
    (hg : ContinuousOn g (Icc a b)) (hg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hgi : IntervalIntegrable g' volume a b) :
    ∫ t in Icc a b, (↑(g t * d t) : ℂ) * 𝐞 (φ t) =
      g b * (𝐞 (φ b) : ℂ) / (2 * π * I) - g a * (𝐞 (φ a) : ℂ) / (2 * π * I) -
      (∫ t in Icc a b, g' t * (𝐞 (φ t) : ℂ)) / (2 * π * I) := by
  have hχ := continuousOn_char hc
  have hh := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    (show ContinuousOn g (uIcc a b) by rwa [uIcc_of_le hab])
    (show ContinuousOn (fun t ↦ (𝐞 (φ t) : ℂ) / (2 * π * I)) (uIcc a b) by
      rw [uIcc_of_le hab]; exact hχ.div_const _)
    (by rw [min_eq_left hab, max_eq_right hab]; exact hg')
    (by rw [min_eq_left hab, max_eq_right hab]; exact primitive hd)
    hgi (hi.smul_continuousOn (show ContinuousOn (fun t ↦ (𝐞 (φ t) : ℂ)) (uIcc a b)
      by rwa [uIcc_of_le hab]))
  simpa only [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab, Complex.real_smul,
    Complex.ofReal_mul, mul_assoc, ← mul_div_assoc, integral_div] using hh

end FourierTransform

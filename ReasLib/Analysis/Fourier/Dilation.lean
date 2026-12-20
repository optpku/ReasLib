/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Dilation and reflection of Fourier transforms on the real line

Signed dilations reverse the frequency when the parameter is negative.
Only the absolute value of the parameter enters the Jacobian.
-/

public section

open MeasureTheory
open scoped FourierTransform ComplexConjugate

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem fourier_comp_div (f : ℝ → E) {T : ℝ} (hT : T ≠ 0) (u : ℝ) :
    𝓕 (fun t ↦ f (t / T)) u = |T| • 𝓕 f (T * u) := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq, ← Measure.integral_comp_div]
  exact integral_congr_ae (.of_forall fun v ↦ by
    dsimp only
    rw [show v / T * (T * u) = v * u by field_simp])

theorem fourier_comp_mul (f : ℝ → E) {T : ℝ} (hT : T ≠ 0) (u : ℝ) :
    𝓕 (fun t ↦ f (T * t)) u = |T|⁻¹ • 𝓕 f (u / T) := by
  simpa only [div_inv_eq_mul, mul_comm _ T, abs_inv, inv_mul_eq_div] using
    fourier_comp_div f (inv_ne_zero hT) u

/-- Conjugating the signal reflects the frequency variable. -/
theorem fourier_conj_apply (f : ℝ → ℂ) (x : ℝ) :
    𝓕 (fun t ↦ conj (f t)) x = conj (𝓕 f (-x)) := by
  rw [fourier_real_eq_integral_exp_smul, fourier_real_eq_integral_exp_smul, ← integral_conj]
  exact integral_congr_ae (.of_forall fun t ↦ by
    simp [smul_eq_mul, ← Complex.exp_conj, map_ofNat])

/-- A Hermitian signal has a real Fourier transform. -/
theorem fourier_im_eq_zero {f : ℝ → ℂ} (hf : ∀ t, f (-t) = conj (f t)) (x : ℝ) :
    (𝓕 f x).im = 0 := by
  have h := Real.fourier_comp_mul f (by norm_num : (-1 : ℝ) ≠ 0) (-x)
  simp only [neg_one_mul, hf, fourier_conj_apply, neg_neg, abs_neg, abs_one, inv_one, one_smul,
    neg_div_neg_eq, div_one] at h
  have := congrArg Complex.im h
  rw [Complex.conj_im] at this
  linarith

end Real

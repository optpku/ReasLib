/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.BoundedVariation.PiecewiseSmooth
import ReasLib.Analysis.Fourier.BoundedVariation
import ReasLib.Analysis.Fourier.ExponentialTransform
import Mathlib.Analysis.Fourier.Inversion

/-!
# Integrated error of the exponential majorant and minorant

The two analytic pieces of the compact window meet at the origin. Gluing
their integral identities gives a common quadratic decay estimate for
every real interpolation parameter. Fourier inversion reduces both
one-sided errors to a single value of the window.
-/

noncomputable section

open Real Complex Set MeasureTheory Filter Topology
open scoped FourierTransform ContDiff Asymptotics

namespace ExponentialKernel

variable {ν : ℝ} (ε : ℝ)

theorem window_primitive (hν : ν ≠ 0) :
    IsBVPrimitiveOn (window ν ε) (deriv (window ν ε)) univ := by
  have hl := (contDiffOn_window_left ε hν).isBVPrimitiveOn (d := deriv (window ν ε))
    (by simp) (fun _ _ ↦ rfl)
  have hr := (contDiffOn_window_right ε hν).isBVPrimitiveOn (d := deriv (window ν ε))
    (by simp) (fun _ _ ↦ rfl)
  exact (hl.append hr (by norm_num) zero_le_one).extend_by_zero (by norm_num)
    (fun _ hx ↦ window_outside ε hν hx)

theorem norm_fourier_window_le (hν : ν ≠ 0) {u : ℝ} (hu : u ≠ 0) :
    ‖𝓕 (window ν ε) u‖ ≤
      (eVariationOn (deriv (window ν ε)) univ).toReal / (2 * π * ‖u‖) ^ 2 := by
  have h := window_primitive ε hν
  exact h.variation.norm_fourier_primitive_le (integrable_window ε hν)
    (fun _ _ ↦ h.sub_eq_integral trivial trivial) u hu

theorem isBigO_fourier_window (hν : ν ≠ 0) :
    𝓕 (window ν ε) =O[cofinite] fun u : ℝ ↦ 1 / u ^ 2 := by
  have h := window_primitive ε hν
  exact h.variation.isBigO_fourier_primitive (integrable_window ε hν)
    (fun _ _ ↦ h.sub_eq_integral trivial trivial)

theorem integrable_fourier_window (hν : ν ≠ 0) : Integrable (𝓕 (window ν ε)) := by
  have h := window_primitive ε hν
  exact h.variation.integrable_fourier_primitive (integrable_window ε hν)
    (fun _ _ ↦ h.sub_eq_integral trivial trivial)

theorem integral_truncated (hν : 0 < ν) : ∫ x, truncated ν x = 1 / ν := by
  change ∫ x, (Ici (0 : ℝ)).indicator (fun t ↦ Real.exp (-ν * t)) x = _
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hν) 0]
  simp

private theorem coth_half (z : ℂ) :
    coth (z / 2) = (Complex.exp z + 1) / (Complex.exp z - 1) := by
  rw [coth_eq, Complex.cosh, Complex.sinh, div_div_div_cancel_right₀ (by norm_num : (2 : ℂ) ≠ 0),
    ← mul_div_mul_right _ _ (Complex.exp_ne_zero (z / 2))]
  simp only [add_mul, sub_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
    add_halves]

theorem integral_fourier_window (hν : ν ≠ 0) :
    ∫ x, (𝓕 (window ν ε) x).re = 1 / (Real.exp ν - 1) + (1 + ε) / 2 := by
  have hf := integrable_fourier_window ε hν
  have hi := (integrable_window ε hν).fourierInv_fourier_eq hf
    (continuous_window ε hν).continuousAt (v := 0)
  have h0 : ∫ x, 𝓕 (window ν ε) x = 𝓕⁻ (𝓕 (window ν ε)) 0 := by
    rw [fourierInv_eq]
    simp
  have hRe : ∫ x, (𝓕 (window ν ε) x).re = (Phi_circ ν ε 0).re := by
    erw [integral_re hf, h0, hi, window_zero]
    rfl
  rw [hRe, Phi_circ, mul_zero, zero_add, coth_half]
  simp only [← ofReal_exp, ← ofReal_one, ← ofReal_ofNat, ← ofReal_sub, ← ofReal_add,
    ← ofReal_mul, ← ofReal_div, ofReal_re]
  have hn : Real.exp ν - 1 ≠ 0 := sub_ne_zero.mpr ((Real.exp_eq_one_iff ν).not.mpr hν)
  field_simp [hn]
  ring

theorem integral_minorant_error (hν : 0 < ν) :
    ∫ x, (truncated ν x - (𝓕 (window ν (-1)) x).re) =
      1 / ν - 1 / (Real.exp ν - 1) := by
  erw [integral_sub (integrable_truncated hν) (integrable_fourier_window (-1) hν.ne').re,
    integral_truncated hν, integral_fourier_window (-1) hν.ne']
  ring

theorem integral_majorant_error (hν : 0 < ν) :
    ∫ x, ((𝓕 (window ν 1) x).re - truncated ν x) =
      1 / (1 - Real.exp (-ν)) - 1 / ν := by
  erw [integral_sub (integrable_fourier_window 1 hν.ne').re (integrable_truncated hν),
    integral_truncated hν, integral_fourier_window 1 hν.ne', Real.exp_neg]
  have he := Real.exp_ne_zero ν
  have he' := (Real.exp_eq_one_iff ν).not.mpr hν.ne'
  field_simp
  ring

end ExponentialKernel

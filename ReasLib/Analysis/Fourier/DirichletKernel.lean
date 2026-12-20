/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Fourier.Interval

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import ReasLib.Analysis.SpecialFunctions.SincIntegral
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# The continuous Dirichlet kernel

We use angular frequency for the cutoff. The Fourier transform itself has
the standard `2π` normalization. Keeping the sinc value at zero makes the
kernel continuous and its integral on a finite window is the ordinary
sinc integral on the dilated window.
-/

@[expose] public section

noncomputable section

open Real Complex Set MeasureTheory Filter
open scoped FourierTransform Topology

namespace FourierTransform

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Inverse Fourier integral truncated at angular frequency `T`. -/
def truncatedInv (F : ℝ → E) (x T : ℝ) : E :=
  (1 / (2 * π) : ℝ) •
    ∫ t in (-T)..T, Complex.exp (((t * x : ℝ) : ℂ) * I) • F (t / (2 * π))

/-- The inverse transform of the symmetric frequency window. -/
def sincKernel (T u : ℝ) : ℂ := ↑(T / π * Real.sinc (T * u))

@[simp] theorem sincKernel_zero (T : ℝ) : sincKernel T 0 = T / (π : ℂ) := by
  simp [sincKernel]

@[fun_prop] theorem continuous_sincKernel (T : ℝ) : Continuous (sincKernel T) := by
  unfold sincKernel
  fun_prop

theorem norm_sincKernel_le (T u : ℝ) : ‖sincKernel T u‖ ≤ |T| / π := by
  rw [sincKernel, norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos Real.pi_pos]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sinc_le_one _)

/-- This form also holds at zero. -/
theorem sincKernel_mul (T u : ℝ) :
    sincKernel T u * (π * (u : ℂ)) = (Real.sin (T * u) : ℂ) := by
  have hs : T * u * Real.sinc (T * u) = Real.sin (T * u) := by
    by_cases h : T * u = 0
    · simp [h]
    rw [Real.sinc_of_ne_zero h, mul_div_cancel₀ _ h]
  rw [sincKernel, ← hs]
  push_cast
  field_simp [Real.pi_ne_zero]

theorem integral_sincKernel (T R : ℝ) :
    (∫ u in (-R)..R, sincKernel T u) =
      (↑(∫ v in (-(T * R))..(T * R), Real.sinc v) : ℂ) / π := by
  unfold sincKernel
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    ← mul_neg, ← intervalIntegral.smul_integral_comp_mul_left]
  simp only [smul_eq_mul, ofReal_mul, ofReal_div]
  ring

theorem tendsto_integral_sincKernel {R : ℝ} (hR : 0 < R) :
    Tendsto (fun T ↦ ∫ u in (-R)..R, sincKernel T u) atTop (𝓝 1) := by
  have ht : Tendsto (fun T : ℝ ↦ T * R) atTop atTop :=
    tendsto_id.atTop_mul_const hR
  have hl := ImproperIntegral.sinc_conditional.1.2.comp
    ((tendsto_neg_atTop_atBot.comp ht).prodMk ht)
  simp_rw [integral_sincKernel]
  simpa only [Function.comp_def, div_self (ofReal_ne_zero.mpr Real.pi_ne_zero)] using
    (continuous_ofReal.continuousAt.tendsto.comp hl).div_const (π : ℂ)

private theorem truncatedInv_fourier_eq_integral_integral
    (f : ℝ → E) (x T : ℝ) :
    truncatedInv (𝓕 f) x T =
      (1 / (2 * π) : ℝ) •
        ∫ t in (-T)..T,
          ∫ y : ℝ, Complex.exp (((t * (x - y) : ℝ) : ℂ) * I) • f y := by
  unfold truncatedInv
  congr 1
  refine intervalIntegral.integral_congr ?_
  intro t _ht
  change Complex.exp (((t * x : ℝ) : ℂ) * I) • 𝓕 f (t / (2 * π)) =
    ∫ y : ℝ, Complex.exp (((t * (x - y) : ℝ) : ℂ) * I) • f y
  rw [Real.fourier_real_eq_integral_exp_smul]
  rw [← MeasureTheory.integral_smul]
  congr with y
  rw [← smul_assoc]
  congr 1
  rw [smul_eq_mul]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]
  ring

/-- The truncated oscillatory Fourier kernel is product-integrable when the
source is integrable. This is the finite-height Fubini input for principal-value
inversion. -/
private theorem integrable_truncated_fourier_kernel_prod
    {f : ℝ → E} (hf : Integrable f) (x T : ℝ) :
    Integrable
      (fun z : ℝ × ℝ => Complex.exp (((z.1 * (x - z.2) : ℝ) : ℂ) * I) • f z.2)
      ((volume.restrict (Set.Ioc (-T) T)).prod volume) := by
  have hconst : Integrable (fun _ : ℝ => (1 : ℂ))
      (volume.restrict (Set.Ioc (-T) T)) := by
    exact MeasureTheory.integrable_const (1 : ℂ)
  have hprod := hconst.smul_prod hf
  refine hprod.mono ?_ ?_
  · exact (by fun_prop : Continuous
        (fun z : ℝ × ℝ => Complex.exp (((z.1 * (x - z.2) : ℝ) : ℂ) * I)))
        |>.aestronglyMeasurable.smul hf.aestronglyMeasurable.comp_snd
  · filter_upwards with z
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    simp

/-- Fubini swaps the finite-height inverse Fourier integral into the standard
Dirichlet-kernel form. The hypothesis `0 ≤ T` is the only orientation condition
needed for the interval integral. -/
theorem truncatedInv_fourier_eq_integral_kernel
    {f : ℝ → E} (hf : Integrable f) (x T : ℝ) (hT : 0 ≤ T) :
    truncatedInv (𝓕 f) x T =
      (1 / (2 * π) : ℝ) •
        ∫ y : ℝ,
          ∫ t in (-T)..T, Complex.exp (((t * (x - y) : ℝ) : ℂ) * I) • f y := by
  rw [truncatedInv_fourier_eq_integral_integral]
  congr 1
  have hle : -T ≤ T := by linarith
  rw [intervalIntegral.integral_of_le hle]
  rw [MeasureTheory.integral_integral_swap
    (integrable_truncated_fourier_kernel_prod (E := E) hf x T)]
  congr with y
  rw [← intervalIntegral.integral_of_le hle]

/-- Convolution with the continuous Dirichlet kernel. -/
theorem truncatedInv_fourier_eq_integral [CompleteSpace E]
    {f : ℝ → E} (hf : Integrable f) (x : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    truncatedInv (𝓕 f) x T = ∫ u : ℝ, sincKernel T u • f (x - u) := by
  rw [truncatedInv_fourier_eq_integral_kernel hf x T hT, ← integral_smul]
  rw [← integral_sub_left_eq_self (fun u : ℝ ↦ sincKernel T u • f (x - u)) volume x]
  congr 1
  ext y
  rw [intervalIntegral.integral_smul_const, integral_exp_mul_I_scaled, sub_sub_cancel,
    ← smul_assoc, Complex.real_smul]
  congr 1
  rw [sincKernel]
  push_cast
  ring

/-- Riemann–Lebesgue cancellation in angular frequency, with no
smoothness condition on the integrable amplitude. -/
theorem tendsto_integral_sin_smul {f : ℝ → E} (hf : Integrable f) :
    Tendsto (fun T : ℝ ↦ ∫ u : ℝ, (Real.sin (T * u) : ℂ) • f u) atTop (𝓝 0) := by
  let g (T u : ℝ) := Complex.exp (-(((T * u : ℝ) : ℂ) * I))
  have hg (T : ℝ) : Integrable (fun u ↦ g T u • f u) := by
    refine hf.mono ((show Continuous (g T) by unfold g; fun_prop).aestronglyMeasurable.smul
      hf.aestronglyMeasurable) ?_
    filter_upwards with u
    simp [g, norm_smul, Complex.norm_exp]
  have he (T : ℝ) : 𝓕 f (T / (2 * π)) = ∫ v, g T v • f v := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr with v
    unfold g
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  have ht := tendsto_id.atTop_div_const (show 0 < 2 * π by positivity)
  have h₁ := (Real.zero_at_infty_fourier f).comp (ht.mono_right atTop_le_cocompact)
  have h₂ := (Real.zero_at_infty_fourier f).comp
    ((tendsto_neg_atTop_atBot.comp ht).mono_right atBot_le_cocompact)
  let c : ℂ := (2 : ℂ)⁻¹ * I
  have h : Tendsto (fun T : ℝ ↦ c • (𝓕 f (T / (2 * π)) - 𝓕 f (-(T / (2 * π)))))
      atTop (𝓝 0) := by simpa using (h₁.sub h₂).const_smul c
  refine h.congr' (Eventually.of_forall fun T ↦ ?_)
  rw [← neg_div, he T, he (-T), ← integral_sub (hg T) (hg (-T)), ← integral_smul]
  congr with u
  rw [← sub_smul, ← smul_assoc]
  congr 1
  simp only [g, c, neg_mul, ofReal_neg, neg_neg, smul_eq_mul]
  symm
  rw [ofReal_sin]
  field_simp
  simpa [mul_comm, mul_left_comm, mul_assoc] using Complex.two_sin ((T * u : ℝ) : ℂ)

end FourierTransform

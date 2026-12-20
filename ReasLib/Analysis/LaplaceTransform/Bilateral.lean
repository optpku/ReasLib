/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Fourier.Dini
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Bilateral Laplace inversion on vertical lines

At fixed real part, weighting the source turns a vertical Laplace transform
into an ordinary Fourier transform. All convergence and truncation estimates
then come from the same Dini formula.
-/

@[expose] public section
noncomputable section

open Real Complex Set MeasureTheory Filter FourierTransform
open scoped FourierTransform Topology

namespace LaplaceTransform

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Exponential weight at real part σ. -/
def weight (σ : ℝ) (f : ℝ → E) (y : ℝ) := Complex.exp (-((σ : ℂ) * y)) • f y

/-- The bilateral transform, with negative exponent. -/
def bilateral (f : ℝ → E) (s : ℂ) : E := ∫ y : ℝ, Complex.exp (-s * y) • f y

theorem bilateral_eq_integral (f : ℝ → ℂ) (s : ℂ) :
    bilateral f s = ∫ y : ℝ, f y * Complex.exp (-s * y) := by
  simp [bilateral, smul_eq_mul, mul_comm]

theorem bilateral_eq_fourier (f : ℝ → E) (s : ℂ) :
    bilateral f s = 𝓕 (weight s.re f) (s.im / (2 * π)) := by
  rw [bilateral, Real.fourier_real_eq_integral_exp_smul]
  congr with y
  rw [weight, ← smul_assoc, smul_eq_mul, ← Complex.exp_add]
  congr 2
  conv => lhs; rw [← re_add_im s]
  push_cast
  field_simp [Real.pi_ne_zero]
  ring

theorem continuous_vertical {f : ℝ → E} {σ : ℝ} (hf : Integrable (weight σ f)) :
    Continuous (fun t : ℝ ↦ bilateral f (σ + t * I)) := by
  have hc : Continuous (𝓕 (weight σ f)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  simp only [bilateral_eq_fourier, add_re, ofReal_re, mul_re, I_re, I_im,
    ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  exact hc.comp (show Continuous (fun t : ℝ ↦ (σ + t * I).im / (2 * π)) by fun_prop)

/-- Truncated inversion evaluated at `log x`. -/
def truncated (f : ℝ → E) (σ x T : ℝ) : E :=
  (1 / (2 * π) : ℝ) • ∫ t in (-T)..T,
    ((x : ℂ) ^ ((σ : ℂ) + t * I)) • bilateral f ((σ : ℂ) + t * I)

theorem truncated_eq_integral (f : ℝ → ℂ) (σ x T : ℝ) :
    truncated f σ x T =
      (1 / (2 * (π : ℂ))) * ∫ t in (-T)..T,
        bilateral f ((σ : ℂ) + t * I) * (x : ℂ) ^ ((σ : ℂ) + t * I) := by
  rw [truncated, Complex.real_smul]
  push_cast
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp only [smul_eq_mul]
  exact mul_comm _ _

theorem truncated_eq_fourier (f : ℝ → E) (σ : ℝ) {x : ℝ} (hx : 0 < x) (T : ℝ) :
    truncated f σ x T = Complex.exp (σ * (Real.log x : ℂ)) •
      truncatedInv (𝓕 (weight σ f)) (Real.log x) T := by
  rw [truncated, truncatedInv, smul_comm (Complex.exp _)]
  congr 1
  rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [bilateral_eq_fourier, ← smul_assoc, smul_eq_mul, ← Complex.exp_add,
    Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
    sub_zero, add_zero, zero_add, mul_one, ofReal_mul]
  congr 2
  ring

theorem norm_truncated (f : ℝ → E) (σ : ℝ) {x : ℝ} (hx : 0 < x) (T : ℝ) :
    ‖truncated f σ x T‖ = x ^ σ * ‖truncatedInv (𝓕 (weight σ f)) (Real.log x) T‖ := by
  rw [truncated_eq_fourier f σ hx, norm_smul, Complex.norm_exp, Real.rpow_def_of_pos hx]
  simp [mul_comm]

variable [CompleteSpace E]

theorem tendsto_truncated_of_dslope {f : ℝ → E} {σ x R : ℝ} (hx : 0 < x) (hR : 0 < R)
    (hg : Integrable (weight σ f))
    (hq : IntegrableOn (fun u ↦ dslope (weight σ f) (Real.log x) (Real.log x - u)) (Ioc (-R) R)) :
    Tendsto (fun T ↦ truncated f σ x T) atTop (𝓝 (f (Real.log x))) := by
  have h := (tendsto_truncatedInv_fourier hg hR hq).const_smul (Complex.exp (σ * (Real.log x : ℂ)))
  simp only [truncated_eq_fourier f σ hx]
  simpa only [weight, ← smul_assoc, smul_eq_mul,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul] using h

/-- Ordinary pointwise inversion needs just continuity and a derivative
at the point of evaluation. -/
theorem tendsto_truncated {f : ℝ → E} {σ x : ℝ} (hx : 0 < x)
    (hg : Integrable (weight σ f)) (hc : Continuous f) (hd : DifferentiableAt ℝ f (Real.log x)) :
    Tendsto (fun T ↦ truncated f σ x T) atTop (𝓝 (f (Real.log x))) := by
  refine tendsto_truncated_of_dslope hx zero_lt_one hg
    (integrableOn_dslope_sub zero_lt_one ?_ ?_)
  · unfold weight
    fun_prop
  · unfold weight
    fun_prop

/-- With a bounded weighted source and bounded derivative the same
constant works at all positive inputs. -/
theorem eventually_norm_truncated_le {f : ℝ → E} {σ B D : ℝ}
    (hg : Integrable (weight σ f)) (hd : Differentiable ℝ (weight σ f))
    (hb : ∀ y, ‖weight σ f y‖ ≤ B) (hD : ∀ y, ‖deriv (weight σ f) y‖ ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T in atTop, ∀ x : ℝ, 0 < x →
      ‖truncated f σ x T‖ ≤ C * x ^ σ := by
  let C := 2 * B + D / π * (2 * 1) + (π * 1)⁻¹ * ∫ y : ℝ, ‖weight σ f y‖
  refine ⟨max C 0, le_max_right .., ?_⟩
  filter_upwards [eventually_norm_truncatedInv_fourier_le hg hd zero_lt_one] with T hT x hx
  rw [norm_truncated f σ hx, mul_comm (max C 0)]
  exact mul_le_mul_of_nonneg_left
    ((hT _ B D (hb _) fun y _ ↦ hD y).trans (le_max_left ..)) (by positivity)

end LaplaceTransform

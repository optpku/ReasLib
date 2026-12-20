/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.SpecialFunctions.Gaussian.Product
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # Inverse powers integrated against a Gaussian-normalized volume -/

public section

open MeasureTheory Real Filter Set
open scoped ENNReal

namespace MeasureTheory.IsGaussianVolume

private lemma lintegral_gamma_kernel {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (c : ℝ) (hc : 0 ≤ c) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (c * (t ^ (s - 1) * exp (-(r * t)))) =
      ENNReal.ofReal (c * ((1 / r) ^ s * Gamma s)) := by
  have he := integral_rpow_mul_exp_neg_mul_Ioi hs hr
  have hi := Integrable.of_integral_ne_zero
    (he.trans_ne (mul_pos (rpow_pos_of_pos (by positivity) _) (Gamma_pos_of_pos hs)).ne')
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul c) ?_, integral_const_mul, he]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mul_nonneg hc (mul_nonneg (rpow_nonneg (le_of_lt ht) _) (exp_pos _).le)

/-- A Mellin transform of the Gaussian. Only measurability and nonnegativity of
the quadratic function are needed in addition to the integral identity. -/
theorem lintegral_inv_add_rpow {V : Type*} [MeasurableSpace V] {μ : Measure V} [SFinite μ]
    {a c s : ℝ} {q : V → ℝ} (h : IsGaussianVolume μ a q) (hc : 0 < c) (ha : a < s)
    (h0 : ∀ x, 0 ≤ q x) (hs : 0 < s) (hq : Measurable q) :
    ∫⁻ x, ENNReal.ofReal ((c + q x)⁻¹ ^ s) ∂μ =
      ENNReal.ofReal (π ^ a / Gamma s * ((1 / c) ^ (s - a) * Gamma (s - a))) := by
  have hΓ := Gamma_pos_of_pos hs
  let K (x : V) (t : ℝ) := (Gamma s)⁻¹ * (t ^ (s - 1) * exp (-((c + q x) * t)))
  have hk (x : V) : ENNReal.ofReal ((c + q x)⁻¹ ^ s) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (K x t) := by
    unfold K
    rw [lintegral_gamma_kernel hs (add_pos_of_pos_of_nonneg hc (h0 x)) _ (by positivity),
      one_div, mul_left_comm, inv_mul_cancel₀ hΓ.ne', mul_one]
  simp_rw [hk]
  rw [lintegral_lintegral_swap (by unfold Function.uncurry K; fun_prop),
    ← lintegral_gamma_kernel (sub_pos.mpr ha) hc _ (by positivity)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' : 0 < t := ht
  let b := (Gamma s)⁻¹ * (t ^ (s - 1) * exp (-(c * t)))
  have heq (x : V) : K x t = b * exp (-t * q x) := by
    unfold K b
    rw [show -((c + q x) * t) = -(c * t) + -t * q x by ring, Real.exp_add]
    ring
  simp_rw [heq]
  rw [← ofReal_integral_eq_lintegral_ofReal ((h.integrable ht').const_mul b)
      (Eventually.of_forall fun x => by unfold b; positivity),
    integral_const_mul, h.integral_exp_eq ht']
  unfold b
  rw [div_rpow pi_pos.le ht'.le, show s - a - 1 = s - 1 - a by ring, rpow_sub ht' (s - 1) a]
  congr 1
  ring

end MeasureTheory.IsGaussianVolume

/-- Euler's beta integral: for Im z > 0 and s > 1/2, the integral over real t of |z + t|^{−2s}
equals √π Γ(s − 1/2)/Γ(s) · (Im z)^{1−2s}. -/
lemma lintegral_norm_add_rpow (z : ℂ) {s} (hz : 0 < z.im) (hs : 1 / 2 < s) : ∫⁻ t : ℝ,
  .ofReal (‖z + t‖ ^ (-2 * s)) = .ofReal (√π * Real.Gamma (s - 1 / 2) / Real.Gamma s * z.im ^
  (-(2 * s - 1))) := by convert! (lintegral_add_left_eq_self _ z.re).trans (IsGaussianVolume.realSq.lintegral_inv_add_rpow
  (pow_pos hz 2) hs sq_nonneg (by bound) (by fun_prop)) using 2 <;> simp (disch := bound) [field, ↓rpow_sub,
  ↓← sqrt_eq_rpow, ↓rpow_neg_eq_inv_rpow, rpow_mul, add_comm, Complex.norm_eq_sqrt_sq_add_sq]

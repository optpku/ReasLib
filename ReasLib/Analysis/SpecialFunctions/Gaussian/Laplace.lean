/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.LaplaceTransform.Strip
public import ReasLib.Analysis.SpecialFunctions.Gaussian.HeatKernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# The heat kernel as a bilateral Laplace test

An exponential times a quadratic Gaussian admits arbitrary vertical strips,
including all derivatives. We normalize the transform with the same heat
kernel as in the Euclidean heat equation.
-/

@[expose] public section
noncomputable section

open Asymptotics Filter MeasureTheory Complex Polynomial LaplaceTransform

namespace Gaussian

variable {b : ℂ} {t : ℝ}

/-- Gaussian decay persists after polynomial weighting, with any prescribed
linear exponential on the right. -/
theorem isBigO_eval_mul_cexp_quadratic (hb : b.re < 0) (c : ℂ) (p : ℂ[X])
    (L : Filter ℝ) (a : ℝ) :
    (fun x : ℝ ↦ p.eval (x : ℂ) * cexp (b * x ^ 2 + c * x)) =O[L]
      fun x ↦ Real.exp (a * x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add, add_mul] using hp.add hq
  | monomial n z =>
    let d := (n : ℝ) + |c.re - a|
    refine IsBigO.of_bound (‖z‖ * Real.exp (d ^ 2 / (-4 * b.re))) (Eventually.of_forall fun x ↦ ?_)
    simp only [eval_monomial, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, norm_exp,
      add_re, ← ofReal_pow, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
      abs_of_pos (Real.exp_pos _), mul_assoc]
    gcongr ‖z‖ * ?_
    calc
      _ ≤ Real.exp |x| ^ n * Real.exp (b.re * x ^ 2 + c.re * x) := by
        gcongr
        linarith [Real.add_one_le_exp |x|]
      _ ≤ _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have h : b.re * |x| ^ 2 + d * |x| ≤ d ^ 2 / (-4 * b.re) := by
          apply (le_div_iff₀ (by linarith : 0 < -4 * b.re)).mpr
          nlinarith [sq_nonneg (2 * b.re * |x| + d)]
        rw [sq_abs] at h
        unfold d at h
        nlinarith [le_abs_self ((c.re - a) * x), abs_mul (c.re - a) x]

theorem smoothStrip_cexp_quadratic (hb : b.re < 0) (c z : ℂ) (l u : ℝ) (k : ℕ) :
    SmoothStrip (fun x : ℝ ↦ z * cexp (b * x ^ 2 + c * x)) l u k := by
  have hor : ContDiff ℝ k (fun x : ℝ ↦ (x : ℂ)) := ofRealCLM.contDiff
  refine ⟨by fun_prop, fun i hi ↦ ?_⟩
  clear hi
  suffices ∃ p : ℂ[X], iteratedDeriv i (fun x : ℝ ↦ z * cexp (b * x ^ 2 + c * x)) =
      fun x : ℝ ↦ p.eval (x : ℂ) * cexp (b * x ^ 2 + c * x) by
    obtain ⟨p, hp⟩ := this
    rw [hp]
    exact ⟨isBigO_eval_mul_cexp_quadratic hb c p atTop l,
      isBigO_eval_mul_cexp_quadratic hb c p atBot u⟩
  induction i with
  | zero => exact ⟨C z, by simp⟩
  | succ i ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨derivative p + p * (C (2 * b) * X + C c), ?_⟩
    rw [iteratedDeriv_succ, hp]
    funext x
    have hd := hasDerivAt_id' (x : ℂ)
    have hg := (((hd.pow 2).const_mul b).add (hd.const_mul c)).cexp
    refine ((p.hasDerivAt (x : ℂ)).mul hg).comp_ofReal.deriv.trans ?_
    norm_num [Pi.pow_apply]
    ring

/-- The real heat kernel tilted by an exponential character. -/
def tiltedHeatKernel (t : ℝ) (c : ℂ) (x : ℝ) : ℂ :=
  cexp (c * x) * heatKernel t x

private theorem tiltedHeatKernel_eq (ht : 0 < t) (c : ℂ) :
    tiltedHeatKernel t c = fun x : ℝ ↦ ((Real.sqrt (4 * Real.pi * t) : ℂ))⁻¹ *
      cexp (((-(4 * t)⁻¹ : ℝ) : ℂ) * x ^ 2 + c * x) := by
  funext x
  simp only [tiltedHeatKernel, heatKernel_real ht, ofReal_mul, ofReal_inv, ofReal_exp, ofReal_neg,
    ofReal_div, ofReal_pow, ofReal_ofNat, Complex.exp_add]
  rw [show -(4 * (t : ℂ))⁻¹ * (x : ℂ) ^ 2 = -(x : ℂ) ^ 2 / (4 * t) by ring]
  ring

theorem smoothStrip_tiltedHeatKernel (ht : 0 < t) (c : ℂ) (l u : ℝ) (k : ℕ) :
    SmoothStrip (tiltedHeatKernel t c) l u k := by
  rw [tiltedHeatKernel_eq ht]
  exact smoothStrip_cexp_quadratic (by rw [ofReal_re]; exact neg_neg_of_pos (by positivity)) _ _ _ _ _

theorem bilateral_tiltedHeatKernel (ht : 0 < t) (c s : ℂ) :
    bilateral (tiltedHeatKernel t c) s = cexp (t * (c - s) ^ 2) := by
  let b : ℂ := ((-(4 * t)⁻¹ : ℝ) : ℂ)
  have hb : b.re < 0 := by dsimp [b]; exact neg_neg_of_pos (by positivity)
  have h := integral_cexp_quadratic hb (c - s) 0
  have hπ : (Real.pi : ℂ) / -b = ((4 * Real.pi * t : ℝ) : ℂ) := by
    unfold b
    push_cast
    simp only [div_eq_mul_inv, neg_neg, mul_inv_rev, inv_inv]
    ring
  have hsq : ((4 * Real.pi * t : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (4 * Real.pi * t) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]
    push_cast
    rfl
  have ht' : 0 - (c - s) ^ 2 / (4 * b) = t * (c - s) ^ 2 := by
    unfold b
    push_cast
    simp only [div_eq_mul_inv, inv_neg, mul_inv_rev, inv_inv]
    ring
  rw [hπ, hsq, ht'] at h
  have hne : (Real.sqrt (4 * Real.pi * t) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  rw [bilateral_eq_integral, tiltedHeatKernel_eq ht, ← inv_mul_cancel_left₀ hne (cexp (t * (c - s) ^ 2)),
    ← h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  change b * _ + _ + _ = _
  ring

end Gaussian

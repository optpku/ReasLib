/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.Fourier.TruncatedExponential
import ReasLib.Analysis.Fourier.ExponentialShift
import ReasLib.Analysis.Fourier.Decay
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Exponential approximation by band-limited functions

Moving the contour in the direction opposite to the frequency gives a
Laplace integral for the error. Its sign follows from monotonicity of the
Bernoulli kernels. The jump at frequency zero is treated by continuity.
-/

noncomputable section
open Real Complex MeasureTheory Set Filter Topology
open scoped FourierTransform

namespace ExponentialKernel

variable {ν x s : ℝ} (ε : ℝ)

/-- On the displaced horizontal segment the pole row is at least one unit
away in scaled coordinates. -/
private theorem shifted_bound (hν : 0 < ν) (hs : |s| = 1) (x : ℝ) (a b : ℂ) :
    ∃ C : ℝ, ∀ T : ℝ, ν + 2 ≤ T → ∀ t : ℝ, |t| ≤ 1 →
      ‖piece ν ε x a b (t + ↑(s * T / (2 * π)) * I)‖ ≤ C * T * Real.exp (s * x * T) := by
  obtain ⟨C, hC, h⟩ := uniform_bounds (isCompact_singleton (x := ν)) ε zero_lt_one
  refine ⟨(‖a‖ + 2 * ‖b‖) * C, fun T hT t ht ↦ ?_⟩
  have hp : 0 < T := by linarith
  let z : ℂ := t + ↑(s * T / (2 * π)) * I
  have hi : 2 * π * z.im = s * T := by
    simp only [z, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, zero_mul, add_zero, zero_add]
    field_simp
  have hrow : 1 ≤ |2 * π * z.im + ν| := by
    have hb := abs_sub_abs_le_abs_add (s * T) ν
    rw [hi]
    rw [abs_mul, hs, abs_of_pos hp, abs_of_pos hν] at hb
    linarith
  have hn : ‖z‖ + 1 ≤ 2 * T := by
    have hm : |z.im| ≤ T := by
      have h₁ := congrArg abs hi
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π), abs_mul, hs, abs_of_pos hp] at h₁
      nlinarith [Real.pi_gt_three, abs_nonneg z.im]
    have hr : |z.re| ≤ 1 := by simpa only [z, add_re, ofReal_re, mul_re, I_re, ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] using ht
    linarith [norm_le_abs_re_add_abs_im z]
  obtain ⟨hc, hd⟩ := h ν (mem_singleton ν) z hrow
  change ‖piece ν ε x a b z‖ ≤ _
  rw [piece, norm_mul, norm_wave, show 2 * π * x * z.im = s * x * T by
    rw [mul_right_comm, hi]; ring]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc
    _ ≤ ‖a‖ * (C * T) + ‖b‖ * (C * (2 * T)) := by
      gcongr
      · exact hc.trans (le_mul_of_one_le_right hC (by linarith))
      · exact hd.trans (mul_le_mul_of_nonneg_left hn hC)
    _ = _ := by ring

private theorem horizontal_tendsto (hν : 0 < ν) (hs : |s| = 1) (hx : s * x < 0)
    (a b : ℂ) {l r : ℝ} (hl : -1 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    Tendsto (fun T : ℝ ↦ HIntegral (piece ν ε x a b) l r (s * T / (2 * π))) atTop (𝓝 0) := by
  obtain ⟨C, h⟩ := shifted_bound ε hν hs x a b
  have ht : Tendsto (fun T : ℝ ↦ -(s * x) * T) atTop atTop :=
    tendsto_id.const_mul_atTop (neg_pos.mpr hx)
  have he := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht
  have hzero : Tendsto (fun T : ℝ ↦ C * T * Real.exp (s * x * T) * |r - l|) atTop (𝓝 0) := by
    convert (he.const_mul (C / -(s * x))).mul_const |r - l| using 1
    · ext1 T
      simp only [Function.comp_apply, pow_one, neg_mul, neg_neg]
      field_simp [(mul_ne_zero_iff.mp hx.ne).1, (mul_ne_zero_iff.mp hx.ne).2]
    · simp
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_ge_atTop (ν + 2)] with T hT
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  apply h T hT t
  rw [uIoc_of_le hlr] at ht
  exact abs_le.mpr ⟨hl.trans ht.1.le, ht.2.trans hr⟩

theorem tendsto_remainder (hν : 0 < ν) (hs : |s| = 1) (hx : s * x < 0) :
    Tendsto (fun T ↦ remainder ν ε x (s * T / (2 * π))) atTop (𝓝 0) := by
  have h := horizontal_tendsto ε hν hs hx
  simpa only [remainder, add_zero] using
    ((h 1 (-1) (l := -1) (r := 1/2) le_rfl (by norm_num) (by norm_num)).add
      (h 1 1 (l := 1/2) (r := 1) (by norm_num) (by norm_num) le_rfl)).add
        (h 0 2 (l := 0) (r := 1/2) (by norm_num) (by norm_num) (by norm_num))

/-- The sign of the shift is chosen to make the exponential decay. -/
theorem tendsto_increment (hν : 0 < ν) (hs : |s| = 1) (hx : s * x < 0) :
    Tendsto (fun T : ℝ ↦ (Real.sin (π * x) : ℂ) ^ 2 / (π : ℂ) ^ 2 *
      ∫ t in (0 : ℝ)..s * T, increment ν ε x t) atTop
        (𝓝 (𝓕 (window ν ε) x - ↑(truncated ν x))) := by
  have hlim := (tendsto_const_nhds (x := 𝓕 (window ν ε) x)).sub
    (tendsto_remainder ε hν hs hx)
  rw [sub_zero] at hlim
  refine (hlim.sub_const (↑(truncated ν x) : ℂ)).congr' ?_
  filter_upwards [eventually_gt_atTop ν] with T hT
  have hp : 0 < T := hν.trans hT
  have hy : 0 ≤ s * T / (2 * π) ∨ s * T / (2 * π) < -ν / (2 * π) := by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hs with rfl | rfl
    · left; positivity
    · right; apply div_lt_div_of_pos_right _ (by positivity); linarith
  have he : (if 0 ≤ s * T / (2 * π) then 0 else (Real.exp (-ν * x) : ℂ)) = ↑(truncated ν x) := by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hs with rfl | rfl
    · rw [ite_eq_left (by positivity), truncated, ite_eq_right (by linarith), ofReal_zero]
    · rw [ite_eq_right (not_le.mpr (div_neg_of_neg_of_pos (by linarith) (by positivity))),
        truncated, ite_eq_left (by linarith)]
  have hh := fourier_shift ν ε x hν hy
  rw [he, mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0)] at hh
  rw [hh]
  ring

/-- Real density for the Laplace representation of the error. -/
def density (ν ε x s t : ℝ) : ℝ :=
  s * ((B ε ↑(ν + s * t)).re - (B ε ν).re) * Real.exp (s * x * t)

theorem continuous_density (ν x s : ℝ) : Continuous (density ν ε x s) := by
  have hc := (B.continuous_ofReal ε).comp
    (show Continuous (fun t : ℝ ↦ ν + s * t) by fun_prop)
  exact (continuous_const.mul ((continuous_re.comp hc).sub continuous_const)).mul (by fun_prop)

theorem density_eq (ν x s t : ℝ) :
    (density ν ε x s t : ℂ) = s * increment ν ε x (s * t) := by
  have h (z : ℝ) : ↑(B ε z).re = B ε z := by apply Complex.ext <;> simp
  rw [density, ofReal_mul, ofReal_mul, ofReal_sub, h, h, increment, ofReal_add, ofReal_mul]
  rw [show s * x * t = x * (s * t) by ring, mul_assoc]

theorem integrableOn_density (ν : ℝ) (hs : |s| = 1) (hx : s * x < 0) :
    IntegrableOn (density ν ε x s) (Ioi 0) := by
  have hm : IntegrableOn (fun t : ℝ ↦ t * Real.exp (s * x * t)) (Ioi 0) := by
    simpa only [Real.rpow_one, neg_neg] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (by norm_num) zero_lt_one
        (neg_pos.mpr hx))
  refine (hm.const_mul ((1 + |ε|) / 2)).mono'
    (continuous_density ε ν x s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp : 0 < t := ht
  let v := ν + s * t
  have hi (w : ℝ) : |(w : ℂ).im| ≤ π / 2 := by simp; positivity
  have h := norm_B_sub_centered_le ε (hi v) (hi ν)
  have hn := norm_sub_norm_le (B ε ↑v - B ε ↑ν) ((↑v - ↑ν) * (ε : ℂ) / 2)
  have hv : ‖(v : ℂ) - ν‖ = t := by
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, show v - ν = s * t by unfold v; ring,
      abs_mul, hs, one_mul, abs_of_pos hp]
  rw [hv] at h
  rw [norm_div, norm_mul, hv, Complex.norm_ofNat, norm_real, Real.norm_eq_abs] at hn
  have hb : |(B ε ↑v).re - (B ε ↑ν).re| ≤ (1 + |ε|) / 2 * t := by
    refine (abs_re_le_norm (B ε ↑v - B ε ↑ν)).trans ?_
    linarith
  rw [Real.norm_eq_abs, density, abs_mul, abs_mul, hs, one_mul, abs_of_pos (Real.exp_pos _),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le

/-- Exact absolutely convergent error integral in both directions. -/
theorem fourier_eq_laplace (hν : 0 < ν) (hs : |s| = 1) (hx : s * x < 0) :
    𝓕 (window ν ε) x = ↑(truncated ν x + (Real.sin (π * x) ^ 2 / π ^ 2) *
      ∫ t in Ioi 0, density ν ε x s t) := by
  have he (T : ℝ) : (↑(∫ t in (0 : ℝ)..T, density ν ε x s t) : ℂ) =
      ∫ t in (0 : ℝ)..s * T, increment ν ε x t := by
    have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := T)
      (f := increment ν ε x) s
    rw [mul_zero, Complex.real_smul, ← intervalIntegral.integral_const_mul] at h
    rw [← h, ← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun t _ ↦ density_eq ε ν x s t
  have h := intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_density ε ν hs hx) tendsto_id
  have hc := ((continuous_ofReal.continuousAt.tendsto.comp h).const_mul
    ((Real.sin (π * x) : ℂ) ^ 2 / (π : ℂ) ^ 2))
  simp only [Function.comp_def, id_eq, he] at hc
  have hn := tendsto_nhds_unique (tendsto_increment ε hν hs hx) hc
  rw [ofReal_add, ofReal_mul, ofReal_div, ofReal_pow, ofReal_pow]
  exact sub_eq_iff_eq_add'.mp hn

private theorem bounds_of_ne (hν : 0 < ν) (hs : |s| = 1) (hx : s * x < 0) :
    (𝓕 (window ν (-1)) x).re ≤ truncated ν x ∧
      truncated ν x ≤ (𝓕 (window ν 1) x).re := by
  rw [fourier_eq_laplace (-1) hν hs hx, fourier_eq_laplace 1 hν hs hx, ofReal_re, ofReal_re]
  constructor
  · refine add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (integral_nonpos_of_ae ?_))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hs with rfl | rfl
    · rw [one_mul]
      exact sub_nonpos.mpr (B_minus_mono (by linarith : ν ≤ ν + 1 * t))
    · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
        (sub_nonneg.mpr (B_minus_mono (by linarith : ν + -1 * t ≤ ν)))
  · refine le_add_of_nonneg_right (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi ?_))
    intro t ht
    have ht' : 0 < t := ht
    refine mul_nonneg ?_ (Real.exp_pos _).le
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hs with rfl | rfl
    · rw [one_mul]
      exact sub_nonneg.mpr (B_plus_mono (by linarith : ν ≤ ν + 1 * t))
    · exact mul_nonneg_of_nonpos_of_nonpos (by norm_num)
        (sub_nonpos.mpr (B_plus_mono (by linarith : ν + -1 * t ≤ ν)))

private theorem continuous_re_fourier (hν : 0 < ν) :
    Continuous (fun x ↦ (𝓕 (window ν ε) x).re) :=
  continuous_re.comp (continuous_fourier_of_integrable (integrable_window ε hν.ne'))

/-- The minorant takes the left limit and the majorant takes the right
limit at the jump. -/
theorem fourier_at_jump (hν : 0 < ν) :
    𝓕 (window ν (-1)) 0 = 0 ∧ 𝓕 (window ν 1) 0 = 1 := by
  have hm : (𝓕 (window ν (-1)) 0).re ≤ 0 := by
    apply le_of_tendsto (Filter.Tendsto.mono_left
      ((continuous_re_fourier (-1) hν).tendsto 0) (nhdsWithin_le_nhds (s := Iio 0)))
    filter_upwards [self_mem_nhdsWithin] with y hy
    simpa [truncated, not_le.mpr (show y < 0 from hy)] using
      (bounds_of_ne hν (s := 1) abs_one (x := y) (by simpa using hy)).1
  have hp : 1 ≤ (𝓕 (window ν 1) 0).re := by
    have he : Tendsto (fun y : ℝ ↦ Real.exp (-ν * y)) (𝓝[>] 0) (𝓝 1) := by
      simpa using (show Continuous (fun y : ℝ ↦ Real.exp (-ν * y)) by fun_prop).continuousAt
        (x := 0) |>.continuousWithinAt (s := Ioi 0) |>.tendsto
    refine le_of_tendsto_of_tendsto he (continuous_re_fourier 1 hν).continuousAt.continuousWithinAt ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : 0 < y := hy
    simpa [truncated, hy'.le] using
      (bounds_of_ne hν (s := -1) (by simp) (x := y) (by linarith)).2
  have hg : (𝓕 (window ν 1) 0).re - (𝓕 (window ν (-1)) 0).re = 1 := by
    simpa using congrArg re (fourier_gap hν.ne' 0)
  constructor <;> apply Complex.ext <;> simp only [zero_re, zero_im, one_re, one_im, fourier_real]
  all_goals linarith

theorem fourier_bounds (hν : 0 < ν) (x : ℝ) :
    (𝓕 (window ν (-1)) x).re ≤ truncated ν x ∧
      truncated ν x ≤ (𝓕 (window ν 1) x).re := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact bounds_of_ne hν (s := 1) abs_one (by simpa)
  · simp [truncated, (fourier_at_jump hν).1, (fourier_at_jump hν).2]
  · exact bounds_of_ne hν (s := -1) (by simp) (by linarith)

/-- Every intermediate tilt is uniformly within a squared sinc of the target. -/
theorem norm_sub_truncated_le (hν : 0 < ν) (hε : |ε| ≤ 1) (x : ℝ) :
    ‖𝓕 (window ν ε) x - ↑(truncated ν x)‖ ≤ Real.sinc (π * x) ^ 2 := by
  have h₁ : (𝓕 (window ν ε) x).re - (𝓕 (window ν (-1)) x).re =
      (ε + 1) / 2 * Real.sinc (π * x) ^ 2 := by
    rw [← sub_re, sub_fourier_window ε hν.ne']
    norm_cast
    simp
  have h₂ : (𝓕 (window ν 1) x).re - (𝓕 (window ν ε) x).re =
      (1 - ε) / 2 * Real.sinc (π * x) ^ 2 := by
    rw [← sub_re, sub_fourier_window 1 hν.ne']
    norm_cast
  have hz : 𝓕 (window ν ε) x = ((𝓕 (window ν ε) x).re : ℂ) := by
    apply Complex.ext <;> simp [fourier_real]
  rw [hz, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le]
  obtain ⟨hl, hu⟩ := fourier_bounds hν x
  obtain ⟨h₃, h₄⟩ := abs_le.mp hε
  constructor <;> nlinarith [sq_nonneg (Real.sinc (π * x))]

/-- Exact interpolation on the nonzero integers. -/
theorem fourier_int (hν : 0 < ν) (hε : |ε| ≤ 1) {n : ℤ} (hn : n ≠ 0) :
    𝓕 (window ν ε) n = ↑(truncated ν n) := by
  have h := norm_sub_truncated_le ε hν hε n
  rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (by exact_mod_cast hn)), mul_comm π,
    Real.sin_int_mul_pi, zero_div, zero_pow (by decide), norm_le_zero_iff, sub_eq_zero] at h
  exact h

end ExponentialKernel

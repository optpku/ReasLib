/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Complex.HyperbolicCotangent
import ReasLib.Analysis.Analytic.Parity
import ReasLib.Analysis.Complex.HorizontalStrip
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Strip bounds for the derivative of the regularized hyperbolic cotangent

The two boundary estimates of Chirre and Helfgott control the derivative
on the strip of half-width π/4 and its divided difference on the strip of
half-width π/2. Both follow by the same maximum principle. The common
estimate near infinity uses only the real part of the argument.
-/

public section

open Real Set
namespace Complex

private theorem norm_deriv_mulCoth_end (z : ℂ) (hz : 1 ≤ |z.re|) (hi : |z.im| ≤ π / 2) :
    ‖deriv mulCoth z‖ ≤ 3 + π / 2 := by
  have hs := abs_re_le_norm_sinh z
  have hp := hz.trans hs
  rw [deriv_mulCoth (norm_pos_iff.mp (zero_lt_one.trans_le hp))]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_coth_le zero_lt_one hz) ?_).trans
    (le_of_eq (show 1 + 1 / 1 + (1 + π / 2) = 3 + π / 2 by ring)))
  rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]
  apply (norm_le_abs_re_add_abs_im z).trans
  nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (one_le_pow₀ hp (n := 2)))]

private lemma norm_on_strip_edges {P : ℂ → Prop} {a : ℝ}
    (hs : ∀ z, P z → P (-z)) (hb : ∀ x : ℝ, P (x + (a : ℂ) * I))
    (z : ℂ) (hz : |z.im| = a) : P z := by
  rcases abs_choice z.im with h | h
  · rw [show z = ↑z.re + ↑a * I by rw [← hz, h, re_add_im]]
    exact hb _
  · rw [show z = -(↑(-z.re) + ↑a * I) by rw [← hz, h]; simp [add_comm]]
    exact hs _ (hb _)

private lemma pi_cosh_two_mul_sub_bounds (x : ℝ) :
    0 < π * Real.cosh (2 * x) - π ^ 2 / 4 - 4 * x ^ 2 := by
  have h_cosh : 1 + 2 * x ^ 2 ≤ Real.cosh (2 * x) := by
    rw [Real.cosh_two_mul, Real.sinh_sq]
    have hx_le := Real.self_le_sinh_iff.mpr (abs_nonneg x)
    linarith [Real.cosh_two_mul x, Real.sinh_sq x,
      show x ^ 2 ≤ Real.sinh x ^ 2 by
        rw [← sq_abs x, ← sq_abs (Real.sinh x), Real.abs_sinh]
        exact pow_le_pow_left₀ (abs_nonneg x) hx_le 2]
  calc 0 < π * (1 - π / 4) := by
        apply mul_pos Real.pi_pos
        linarith [Real.pi_lt_four]
    _ = π - π ^ 2 / 4 := by ring
    _ ≤ (π - π ^ 2 / 4) + (2 * π - 4) * x ^ 2 := by
      have : 0 ≤ 2 * π - 4 := by linarith [Real.pi_gt_three]
      linarith [mul_nonneg this (sq_nonneg x)]
    _ = π * (1 + 2 * x ^ 2) - π ^ 2 / 4 - 4 * x ^ 2 := by ring
    _ ≤ π * Real.cosh (2 * x) - π ^ 2 / 4 - 4 * x ^ 2 := by
      apply sub_le_sub_right; apply sub_le_sub_right
      exact mul_le_mul_of_nonneg_left h_cosh Real.pi_pos.le

private theorem norm_deriv_mulCoth_quarter (x : ℝ) :
    ‖deriv mulCoth (↑x + ↑(π / 4) * I)‖ < 1 := by
  let z₀ := (↑x + ↑(π / 4) * I)
  have h_snz : sinh z₀ ≠ 0 :=
    sinh_ne_zero_of_abs_im_lt (by simp only [z₀, add_im, mul_im, ofReal_im, ofReal_re, I_im, I_re, zero_mul, mul_one, add_zero, zero_add]; rw [abs_lt]; constructor <;> linarith [Real.pi_pos])
      (fun h ↦ by simpa [z₀, Real.pi_ne_zero] using congrArg im h)
  have h_deriv_eq := deriv_mulCoth_eq h_snz
  have h_normSq : ‖deriv mulCoth z₀‖^2 = 1 - (π * Real.cosh (2 * x) - π ^ 2 / 4 - 4 * x ^ 2) / (Real.cosh (2 * x) ^ 2) := by
    rw [h_deriv_eq, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm]
    have h_snz_normSq : Complex.normSq (Complex.sinh z₀) = Real.cosh (2 * x) / 2 := by
      rw [← Complex.sq_norm, norm_sinh_sq]
      have : z₀.re = x := by simp [z₀]
      have : z₀.im = π / 4 := by simp [z₀]
      rw [this, ‹z₀.re = x›, Real.sin_pi_div_four]
      have : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity)]
        norm_num
      rw [this, Real.sinh_sq, Real.cosh_two_mul, Real.cosh_sq' x]
      field_simp; ring
    have h_num : Complex.sinh (2 * z₀) / 2 - z₀ = -x + (Real.cosh (2 * x) / 2 - π / 4) * Complex.I := by
      rw [show 2 * z₀ = ↑(2 * x) + ↑(π / 2) * Complex.I by simp [z₀]; ring,
          Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
      norm_cast
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp [z₀]; ring
    rw [h_num, pow_two, Complex.normSq_mul, h_snz_normSq]
    rw [show -↑x + (↑(Real.cosh (2 * x)) / 2 - ↑π / 4) * Complex.I =
             ↑(-x) + ↑(Real.cosh (2 * x) / 2 - π / 4) * Complex.I by push_cast; simp,
        Complex.normSq_add_mul_I]
    field_simp [(Real.cosh_pos (2 * x)).ne.symm]
    ring
  have h_pos : 0 < (π * Real.cosh (2 * x) - π ^ 2 / 4 - 4 * x ^ 2) := pi_cosh_two_mul_sub_bounds x
  have h_normSq_lt : ‖deriv mulCoth z₀‖^2 < 1 := by
    rw [h_normSq]; linarith [div_pos h_pos (by positivity : 0 < Real.cosh (2 * x) ^ 2)]
  nlinarith [norm_nonneg (deriv mulCoth z₀), sq_nonneg (‖deriv mulCoth z₀‖)]


/-- Strict contraction of the derivative on the closed quarter strip. -/
theorem norm_deriv_mulCoth_lt_one {z : ℂ} (hz : |z.im| ≤ π / 4) : ‖deriv mulCoth z‖ < 1 := by
  refine PhragmenLindelof.horizontal_strip_strict (by positivity)
    (fun w hw ↦ (analyticAt_mulCoth_of_abs_im_lt ?_).deriv)
    (fun w hw hi ↦ norm_deriv_mulCoth_end w hw (hi.trans (by linarith [Real.pi_pos])))
    (norm_on_strip_edges ?_ norm_deriv_mulCoth_quarter) (by simp) hz
  · exact lt_of_le_of_lt hw (by linarith [Real.pi_pos])
  · intro w hw
    simpa only [deriv_mulCoth_odd w, norm_neg] using hw

/-- Nonexpansiveness of the regularized product along any chord in the strip. -/
theorem norm_mulCoth_sub_le {z w : ℂ} (hz : |z.im| ≤ π / 4) (hw : |w.im| ≤ π / 4) :
    ‖mulCoth z - mulCoth w‖ ≤ ‖z - w‖ := by
  have hc : Convex ℝ {v : ℂ | |v.im| ≤ π / 4} := by
    simp_rw [abs_le]
    exact (convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _)
  rw [← one_mul ‖z - w‖]
  exact hc.norm_image_sub_le_of_norm_deriv_le
    (fun v hv ↦ (analyticAt_mulCoth_of_abs_im_lt
      (lt_of_le_of_lt hv (by linarith [Real.pi_pos]))).differentiableAt)
    (fun v hv ↦ (norm_deriv_mulCoth_lt_one hv).le) hw hz

private lemma sinh_two_mul_div_two_sub_z (z : ℂ) :
    Complex.sinh (2 * z) / 2 - z =
    ↑(Real.sinh (2 * z.re) / 2 * Real.cos (2 * z.im) - z.re) +
    ↑(Real.cosh (2 * z.re) / 2 * Real.sin (2 * z.im) - z.im) * Complex.I := by
  rw [show 2 * z = ↑(2 * z.re) + ↑(2 * z.im) * Complex.I by apply Complex.ext <;> simp,
      Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
  norm_cast
  apply Complex.ext <;> simp <;> ring

private lemma half_strip_real_bound (x : ℝ) :
    (x + Real.sinh x * Real.cosh x) ^ 2 + (π / 2) ^ 2 ≤ (x ^ 2 + (π / 2) ^ 2) * Real.cosh x ^ 4 := by

  have hx : x ^ 2 ≤ Real.sinh x ^ 2 := by
    rw [← sq_abs x, ← sq_abs (Real.sinh x), Real.abs_sinh]
    exact pow_le_pow_left₀ (abs_nonneg x) (Real.self_le_sinh_iff.mpr (abs_nonneg _)) 2
  have ha : 2 ≤ (π / 2) ^ 2 := by nlinarith [Real.pi_gt_three]
  calc
    _ ≤ 2 * Real.sinh x ^ 2 * (1 + Real.cosh x ^ 2) + (π / 2) ^ 2 := by
      nlinarith [sq_nonneg (x - Real.sinh x * Real.cosh x)]
    _ = 2 * (Real.cosh x ^ 4 - 1) + (π / 2) ^ 2 := by rw [Real.sinh_sq]; ring
    _ ≤ (π / 2) ^ 2 * (Real.cosh x ^ 4 - 1) + (π / 2) ^ 2 := by
      gcongr
      exact sub_nonneg.mpr (one_le_pow₀ (Real.one_le_cosh _))
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ Real.cosh x ^ 4 by positivity)]

private theorem norm_deriv_mulCoth_half (x : ℝ) :
    ‖deriv mulCoth (↑x + ↑(π / 2) * I)‖ ≤ ‖(↑x + ↑(π / 2) * I : ℂ)‖ := by
  let z₀ := (↑x + ↑(π / 2) * I)
  have h_snz : sinh z₀ ≠ 0 :=
    sinh_ne_zero_of_abs_im_lt (by simp only [z₀, add_im, mul_im, ofReal_im, ofReal_re, I_im, I_re, zero_mul, mul_one, add_zero, zero_add]; rw [abs_lt]; constructor <;> linarith [Real.pi_pos])
      (fun h ↦ by simpa [z₀, Real.pi_ne_zero] using congrArg im h)
  have h_deriv_eq := deriv_mulCoth_eq h_snz
  rw [h_deriv_eq, norm_div, norm_pow]
  have h_snz_norm_pos : 0 < ‖Complex.sinh z₀‖ := norm_pos_iff.mpr h_snz
  rw [div_le_iff₀ (pow_pos h_snz_norm_pos 2)]
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : 2 ≠ 0)).mp
  rw [mul_pow, ← pow_mul]
  have h_normSq_lhs : Complex.normSq (Complex.sinh (2 * z₀) / 2 - z₀) = (x + Real.sinh x * Real.cosh x) ^ 2 + (π / 2) ^ 2 := by
    rw [sinh_two_mul_div_two_sub_z, Complex.normSq_add_mul_I]
    simp only [ofReal_div, ofReal_ofNat, add_re, ofReal_re, mul_re, div_ofNat_re, I_re, mul_zero,
      div_ofNat_im, ofReal_im, zero_div, I_im, mul_one, sub_self, add_zero, add_im, mul_im,
      zero_add, z₀]
    rw [show 2 * (π / 2) = π by ring, Real.cos_pi, Real.sin_pi, Real.sinh_two_mul]
    ring
  have h_normSq_rhs : normSq z₀ * ‖Complex.sinh z₀‖ ^ (2 * 2) = (x ^ 2 + (π / 2) ^ 2) * Real.cosh x ^ 4 := by
    rw [pow_mul, norm_sinh_sq z₀]
    rw [show z₀ = ↑x + ↑(π / 2) * I from by simp [z₀], Complex.normSq_add_mul_I]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      add_zero, sub_zero, mul_zero, mul_one, zero_add]
    rw [Real.sin_pi_div_two]
    norm_num; rw [← Real.cosh_sq]
    ring_nf; simp
  simp only [Complex.sq_norm, h_normSq_lhs]
  erw [h_normSq_rhs]
  exact half_strip_real_bound x


/-- The divided difference of the derivative has norm at most one in the half strip. -/
theorem norm_dslope_deriv_mulCoth_le_one {z : ℂ} (hz : |z.im| ≤ π / 2) :
    ‖dslope (deriv mulCoth) 0 z‖ ≤ 1 := by
  have he {w : ℂ} (hw : w ≠ 0) :
      ‖dslope (deriv mulCoth) 0 w‖ = ‖deriv mulCoth w‖ / ‖w‖ := by
    rw [dslope_of_ne _ hw, slope_def_field, deriv_mulCoth_zero, sub_zero, sub_zero, norm_div]
  refine PhragmenLindelof.horizontal_strip_bounded (by positivity)
    (fun w hw ↦ (analyticAt_mulCoth_of_abs_im_lt
      (lt_of_le_of_lt hw (by linarith [Real.pi_pos]))).deriv.dslope 0)
    (R := 1) (M := 3 + π / 2) ?_ ?_ hz
  · intro w hw hi
    have hp := hw.trans (abs_re_le_norm w)
    rw [he (norm_pos_iff.mp (zero_lt_one.trans_le hp))]
    exact (div_le_self (norm_nonneg _) hp).trans (norm_deriv_mulCoth_end w hw hi)
  · intro w hw
    have hn : w ≠ 0 := by rintro rfl; simp at hw; linarith [Real.pi_pos]
    rw [he hn, div_le_one (norm_pos_iff.mpr hn)]
    refine norm_on_strip_edges (P := fun v ↦ ‖deriv mulCoth v‖ ≤ ‖v‖) ?_
      norm_deriv_mulCoth_half w hw
    intro v hv
    simpa only [deriv_mulCoth_odd v, norm_neg] using hv

/-- The derivative vanishes at the origin and grows at most linearly in the half strip. -/
theorem norm_deriv_mulCoth_le {z : ℂ} (hz : |z.im| ≤ π / 2) : ‖deriv mulCoth z‖ ≤ ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hn
  · simp
  have h := norm_dslope_deriv_mulCoth_le_one hz
  rwa [dslope_of_ne _ hn, slope_def_field, deriv_mulCoth_zero, sub_zero, sub_zero,
    norm_div, div_le_one (norm_pos_iff.mpr hn)] at h

end Complex

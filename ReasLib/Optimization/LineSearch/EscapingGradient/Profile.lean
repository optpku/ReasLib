/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An analytic profile for a nonconverging exact steepest descent run -/

public section

noncomputable section

open Real

namespace LineSearch.EscapingGradient

/-- A periodic function with derivative one at all integers. -/
def wave (x : ℝ) : ℝ := sin (x * (2 * π)) / (2 * π)

/-- At integers the values are 1 + exp(-n) and the derivative is always -1.
Between integers a growing nonnegative term forces global line minima. -/
def H (x : ℝ) : ℝ :=
  1 + exp (wave x - x) - wave x + 4 * exp (x + 1) * sin (x * π) ^ 2

lemma wave_shift (n : ℕ) (t : ℝ) : wave (n + t) = wave t := by
  unfold wave
  rw [add_mul, add_comm, sin_add_nat_mul_two_pi]

lemma wave_nat (n : ℕ) : wave n = 0 := by
  simpa [show wave 0 = 0 by simp [wave]] using wave_shift n 0

lemma wave_neg (t : ℝ) : wave (-t) = -wave t := by
  simp [wave, neg_div]

lemma wave_le {t : ℝ} (h : 0 ≤ t) : wave t ≤ t := by
  rw [wave, div_le_iff₀ (by positivity)]
  exact sin_le (by positivity)

lemma wave_abs (t : ℝ) : |wave t| ≤ |t| := by
  rw [wave, abs_div, abs_of_pos (by positivity : 0 < 2 * π),
    div_le_iff₀ (by positivity)]
  simpa only [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] using
    (abs_sin_le_abs (x := t * (2 * π)))

lemma H_pos (x : ℝ) : 0 < H x := by
  have h : wave x ≤ 1 := by
    rw [wave, div_le_iff₀ (by positivity)]
    linarith [two_le_pi, sin_le_one (x * (2 * π))]
  exact add_pos_of_pos_of_nonneg (by linarith [exp_pos (wave x - x)])
    (mul_nonneg (by positivity) (sq_nonneg _))

lemma H_nat (n : ℕ) : H n = 1 + exp (-(n:ℝ)) := by
  simp [H, wave_nat, sin_nat_mul_pi]

lemma H_smooth (r : WithTop ℕ∞) : ContDiff ℝ r H := by
  unfold H wave
  fun_prop

lemma H_deriv (n : ℕ) : HasDerivAt H (-1) (n:ℝ) := by
  have hid := hasDerivAt_id' (n:ℝ)
  have hw : HasDerivAt wave 1 (n:ℝ) := by
    have h := (hid.mul_const (2*π)).sin.div_const (2*π)
    simpa [cos_nat_mul_two_pi, pi_pos.ne'] using! h
  have ht := (hid.mul_const π).sin
  have hd := ((((hw.sub hid).exp.const_add 1).sub hw).add
    (((hid.add_const 1).exp.const_mul 4).mul (ht.pow 2)))
  simpa [sin_nat_mul_pi, H, Pi.pow_def, Pi.add_def, Pi.sub_def, Pi.mul_def] using! hd

lemma sin_sq_shift (n : ℕ) (t : ℝ) :
    sin (((n : ℝ) + t) * π) ^ 2 = sin (t * π) ^ 2 := by
  rw [add_mul, add_comm, sin_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm n, pow_mul]
  norm_num

lemma sine_barrier {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/2) :
    (2*v)^2 ≤ sin (v*π)^2 := by
  apply pow_le_pow_left₀ (by positivity)
  simpa [show π / 2 * (2*v) = v*π by ring] using
    le_sin_mul (x := 2*v) (by positivity) (by linarith)

lemma wave_remainder {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    u - wave u ≤ 6 * u^2 := by
  have hl : u * (2*π) ≤ 4 := by nlinarith [pi_le_four, pi_pos]
  have hp : 0 ≤ u * (2*π) := by positivity
  have ht := sin_ge_sub_cube hp
  rw [wave, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  have hx : u^2 * (2*π)^2 ≤ 36 * u := by
    have := mul_le_mul hl pi_le_four pi_pos.le (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left this hu]
  nlinarith only [ht, mul_le_mul_of_nonneg_right hx hp]

private lemma left_strip (n : ℕ) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/2) :
    2*v ≤ exp (-(n:ℝ)) + 4 * exp (n+v) * sin (v*π)^2 := by
  have ht : exp n * v^2 ≤ 4 * exp (n+v) * sin (v*π)^2 := by
    have he : exp n ≤ 4 * exp (n + v) :=
      le_trans (exp_le_exp.mpr (le_add_of_nonneg_right hv))
        (by linarith [exp_pos ((n:ℝ)+v)])
    apply mul_le_mul he _ (sq_nonneg _) (by positivity)
    nlinarith [sine_barrier hv hv', sq_nonneg v]
  refine le_trans ?_ (add_le_add_right ht _)
  apply (mul_le_mul_iff_right₀ (exp_pos n)).mp
  rw [mul_add, ← exp_add, add_neg_cancel, exp_zero]
  nlinarith [sq_nonneg (exp (n:ℝ) * v - 1)]

private lemma strict_support (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    0 < (1-exp (-(n:ℝ))) * (t - wave t) + t^2 + 4 * exp (n+t+1) * sin (t*π)^2 := by
  have ha := exp_pos (-(n:ℝ))
  have hb : 0 ≤ 1-exp (-(n:ℝ)) := sub_nonneg.mpr (exp_le_one_iff.mpr (by simp))
  rcases lt_or_gt_of_ne ht with h | h
  · by_cases h1 : -(1/2) ≤ t
    · have hs : wave t - t ≤ 6 * t^2 := by
        simpa [wave_neg, neg_sq, sub_eq_add_neg, add_comm] using
          wave_remainder (u := -t) (by linarith) (by linarith)
      have hk : (2*t)^2 ≤ sin (t*π)^2 := by
        simpa [neg_mul, mul_neg, sin_neg, neg_sq] using
          sine_barrier (v := -t) (by linarith) (by linarith)
      have he : 1 ≤ exp (n+t+1) := one_le_exp_iff.mpr (by linarith [(Nat.cast_nonneg (α:=ℝ) n)])
      have hz := mul_le_mul_of_nonneg_right he (sq_nonneg (sin (t*π)))
      nlinarith only [sq_pos_of_ne_zero ht, hz, hk, mul_le_mul_of_nonneg_left hs hb,
        mul_nonneg ha.le (sq_nonneg t)]
    · let v := 1 + t
      have hw : wave t = wave v := by simpa [v] using (wave_shift 1 t).symm
      have hv' : v ≤ 1/2 := by unfold v; linarith
      rw [hw]
      by_cases hv : 0 ≤ v
      · have hs : sin (t*π)^2 = sin (v*π)^2 := by
          simpa [v] using (sin_sq_shift 1 t).symm
        rw [hs, show (n:ℝ) + t + 1 = n + v by unfold v; ring]
        have hsub : -1 ≤ t - wave v := by linarith [wave_le hv, show v = 1+t from rfl]
        have hp := left_strip n hv hv'
        have hl := mul_le_mul_of_nonneg_left hsub hb
        rcases hv.eq_or_lt with hx | hx
        · have he : t = -1 := by unfold v at hx; linarith
          nlinarith [mul_nonneg (show 0 ≤ 4 * exp (n+v) by positivity) (sq_nonneg (sin (v*π)))]
        · have hv2 : 0 < (1+t)^2 := sq_pos_of_pos hx
          unfold v at *
          nlinarith only [hl, hp, hv2]
      · have hsub : 2 * v - 1 ≤ t - wave v := by
          have hk := wave_abs v
          rw [abs_of_neg (lt_of_not_ge hv)] at hk
          linarith [le_abs_self (wave v), show v = 1+t from rfl]
        have he := mul_le_mul_of_nonneg_left hsub hb
        have hj := mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_ge hv)
        apply add_pos_of_pos_of_nonneg _ (by positivity)
        unfold v at *
        nlinarith only [he, hj, ha, sq_nonneg (1+t)]
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (mul_nonneg hb (sub_nonneg.mpr (wave_le h.le))) (sq_pos_of_pos h))
      (by positivity)

/-- A different strict quadratic support at each nonnegative integer. -/
theorem strict_min (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    H n < H (n + t) + t + t^2 := by
  have hl := mul_le_mul_of_nonneg_left (add_one_le_exp (wave t - t))
    (exp_pos (-(n:ℝ))).le
  rw [← exp_add, show -(n:ℝ) + (wave t - t) = wave t - (n + t) by ring] at hl
  rw [H_nat, H, wave_shift, sin_sq_shift]
  linarith only [strict_support n ht, hl]

end LineSearch.EscapingGradient

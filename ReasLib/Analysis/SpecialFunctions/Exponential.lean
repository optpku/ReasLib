/-
Source: https://github.com/YuanheZ/lean-stat-learning-theory
Integration reference: https://github.com/optpku/ReasBook
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao, ReasBook, Zichen Wang, Wanli Ma, Zaiwen Wen, ReasLib, lean-stat-learning-theory,
  Yuanhe Zhang, Jason D. Lee, Fanghui Liu
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import ReasLib.Analysis.Calculus.DerivativeSign
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The real exponential power series

For every real `x`, the series with terms `x^n / n!` converges absolutely
and sums to `exp x`. Its value at zero is one, and differentiating the sum
recovers the sum itself. Evaluating at one gives Euler's number as the sum
of the reciprocal factorials. A signed quadratic bound controls the exponential
when the argument has absolute value less than three. A uniform Taylor
remainder and an exact bound for exponentially damped powers give estimates
valid at every nonnegative frequency.

## References

* Terence Tao, *Analysis II*, Section 4.5.
* Jiří Lebl, *Basic Analysis I: Introduction to Real Analysis*, Sections 2.6 and 6.2.
-/

@[expose] public section

/-- Euler's number is the value of the real exponential function at one. -/
noncomputable def realEulerNumber : ℝ :=
  Real.exp 1

/-- Euler's number equals the sum of the reciprocal factorial series. -/
lemma realEulerNumber_eq_tsum :
    realEulerNumber = ∑' n : ℕ, (1 : ℝ) / (n.factorial : ℝ) := by
  rw [realEulerNumber, Real.exp_eq_exp_ℝ]
  simpa using
    congrArg (fun f : ℝ → ℝ => f 1) (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ))


/-- The real exponential power series is absolutely summable and sums to the exponential. -/
lemma exp_series_abs_convergent (x : ℝ) :
    Summable (fun n : ℕ => ‖x ^ n / (Nat.factorial n : ℝ)‖) ∧
      tsum (fun n : ℕ => x ^ n / (Nat.factorial n : ℝ)) = Real.exp x := by
  have hs : Summable (fun n : ℕ => (|x| : ℝ) ^ n / (Nat.factorial n : ℝ)) :=
    Real.summable_pow_div_factorial |x|
  have hnorm : (fun n : ℕ => ‖x ^ n / (Nat.factorial n : ℝ)‖) =
      fun n : ℕ => |x| ^ n / (Nat.factorial n : ℝ) := by
    funext n
    simp [Real.norm_eq_abs]
  refine ⟨by simpa [hnorm] using hs, ?_⟩
  rw [Real.exp_eq_exp_ℝ]
  simpa using (congrArg (fun f : ℝ → ℝ => f x) (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ))).symm

namespace Real

/-- The real exponential power series evaluated at `x` is the sum of `x^n / n!`
over all natural numbers `n`. -/
noncomputable def expSeriesSum (x : ℝ) : ℝ :=
  ∑' n : ℕ, x ^ n / (n.factorial : ℝ)

/-- The sum of the real exponential power series at `x` equals `Real.exp x`. -/
theorem expSeriesSum_eq_exp (x : ℝ) : expSeriesSum x = exp x :=
  (_root_.exp_series_abs_convergent x).2

end Real

namespace Real

/-- The factorial power series has value one at zero. -/
@[simp] lemma expSeriesSum_zero : expSeriesSum 0 = 1 := by
  rw [expSeriesSum_eq_exp, Real.exp_zero]

/-- The factorial power series is its own derivative. -/
lemma hasDerivAt_expSeriesSum (x : ℝ) :
    HasDerivAt expSeriesSum (expSeriesSum x) x := by
  rw [show expSeriesSum = exp from funext expSeriesSum_eq_exp]
  exact Real.hasDerivAt_exp x

/-- For `z < 1`, `exp z ≤ 1 / (1 - z)` follows from `1 - z ≤ exp (-z)`. -/
lemma exp_le_one_div_one_sub {z : ℝ} (hz : z < 1) : exp z ≤ 1 / (1 - z) := by
  have h := mul_le_mul_of_nonneg_right (one_sub_le_exp_neg z) (exp_pos z).le
  rw [exp_neg, inv_mul_cancel₀ (exp_pos z).ne'] at h
  exact (le_div_iff₀ (sub_pos.mpr hz)).2 (by simpa only [mul_comm] using h)

private lemma exp_le_taylor_four_add_abs_fifth_of_abs_le_three {u : ℝ}
    (hu : |u| ≤ 3) :
    Real.exp u ≤ (∑ m ∈ Finset.range 5, u ^ m / (m.factorial : ℝ)) + |u| ^ 5 / 60 := by
  have hcomplex :
      ‖Complex.exp (u : ℂ) -
          ∑ m ∈ Finset.range 5, (u : ℂ) ^ m / (m.factorial : ℂ)‖ ≤
        ‖(u : ℂ)‖ ^ 5 / (Nat.factorial 5 : ℝ) * 2 := by
    apply Complex.exp_bound'
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
    nlinarith [abs_nonneg u, hu]
  have hcast :
      ((Real.exp u - ∑ m ∈ Finset.range 5, u ^ m / (m.factorial : ℝ) : ℝ) : ℂ) =
        Complex.exp (u : ℂ) -
          ∑ m ∈ Finset.range 5, (u : ℂ) ^ m / (m.factorial : ℂ) := by
    simp [Complex.ofReal_exp, Complex.ofReal_sum, Complex.ofReal_pow]
  have hreal_abs :
      |Real.exp u - ∑ m ∈ Finset.range 5, u ^ m / (m.factorial : ℝ)| ≤
        |u| ^ 5 / (Nat.factorial 5 : ℝ) * 2 := by
    rw [← Real.norm_eq_abs]
    rw [← Complex.norm_real
      (Real.exp u - ∑ m ∈ Finset.range 5, u ^ m / (m.factorial : ℝ))]
    rw [hcast]
    simpa [Complex.norm_real, Real.norm_eq_abs] using hcomplex
  have hupper := (abs_sub_le_iff.mp hreal_abs).1
  calc
    Real.exp u ≤ (∑ m ∈ Finset.range 5, u ^ m / (m.factorial : ℝ)) +
        |u| ^ 5 / (Nat.factorial 5 : ℝ) * 2 := by
          linarith
    _ = (∑ m ∈ Finset.range 5, u ^ m / (m.factorial : ℝ)) + |u| ^ 5 / 60 := by
          ring

/-- For `|u| < 3`, the real exponential is bounded by the Bernstein quadratic
envelope `1 + u + (u² / 2) / (1 - |u| / 3)`. -/
lemma exp_le_bernstein_quadratic_of_abs_lt_three {u : ℝ} (hu : |u| < 3) :
    Real.exp u ≤ 1 + u + (u ^ 2 / 2) / (1 - |u| / 3) := by
  have htaylor := exp_le_taylor_four_add_abs_fifth_of_abs_le_three (le_of_lt hu)
  have hpoly :
      (∑ m ∈ Finset.range 5, u ^ m / (m.factorial : ℝ)) + |u| ^ 5 / 60 ≤
        1 + u + (u ^ 2 / 2) / (1 - |u| / 3) := by
    by_cases hu_nonneg : 0 ≤ u
    · have habs : |u| = u := abs_of_nonneg hu_nonneg
      have hdenpos : 0 < 1 - u / 3 := by
        have hu_lt : u < 3 := by simpa [habs] using hu
        linarith
      rw [habs]
      norm_num [Finset.sum_range_succ, Nat.factorial]
      have htail :
          u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 60 ≤
            (u ^ 2 / 2) / (1 - u / 3) := by
        rw [le_div_iff₀ hdenpos]
        ring_nf
        have hquad : 0 ≤ 5 - u + 2 * u ^ 2 := by
          nlinarith [sq_nonneg (u - 1 / 4)]
        nlinarith [mul_nonneg (sq_nonneg (u ^ 2)) hquad]
      linarith
    · have hu_nonpos : u ≤ 0 := le_of_lt (not_le.mp hu_nonneg)
      have habs : |u| = -u := abs_of_nonpos hu_nonpos
      have hneg_lt : -u < 3 := by
        have h := (abs_lt.mp hu).1
        linarith
      have hdenpos : 0 < 1 - (-u) / 3 := by linarith
      rw [habs]
      norm_num [Finset.sum_range_succ, Nat.factorial]
      let v : ℝ := -u
      have hv_nonneg : 0 ≤ v := by simp [v, hu_nonpos]
      have hv_lt : v < 3 := by simpa [v] using hneg_lt
      have hv_le : v ≤ 3 := hv_lt.le
      have hdenpos_v : 0 < 1 - v / 3 := by linarith
      have htail_v :
          v ^ 2 / 2 - v ^ 3 / 6 + v ^ 4 / 24 + v ^ 5 / 60 ≤
            (v ^ 2 / 2) / (1 - v / 3) := by
        rw [le_div_iff₀ hdenpos_v]
        ring_nf
        have hv_sq_le_three_mul : v ^ 2 ≤ 3 * v := by
          nlinarith [mul_nonneg hv_nonneg (sub_nonneg.mpr hv_le)]
        have hv_sq_le : v ^ 2 ≤ 9 := by nlinarith
        have hv_cube_nonneg : 0 ≤ v ^ 3 := by
          nlinarith [mul_nonneg hv_nonneg (sq_nonneg v)]
        have hfactor : 0 ≤ 120 - 35 * v - v ^ 2 + 2 * v ^ 3 := by
          nlinarith
        nlinarith [mul_nonneg (mul_nonneg hv_nonneg (sq_nonneg v)) hfactor]
      have htail_raw :
          (-u) ^ 2 / 2 - (-u) ^ 3 / 6 + (-u) ^ 4 / 24 + (-u) ^ 5 / 60 ≤
            ((-u) ^ 2 / 2) / (1 - (-u) / 3) := by
        simpa [v] using htail_v
      have htail_simpl :
          u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + (-u) ^ 5 / 60 ≤
            (u ^ 2 / 2) / (1 - -u / 3) := by
        ring_nf at htail_raw ⊢
        exact htail_raw
      nlinarith [htail_simpl]
  exact htaylor.trans hpoly

/-- A global bound for the first-order Taylor remainder of the real exponential. -/
theorem abs_exp_sub_one_sub_le_sq_mul_exp (x : ℝ) :
    |exp x - 1 - x| ≤ x ^ 2 * exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 2
  have hs : ∑ j ∈ Finset.range 2, (x : ℂ) ^ j / (j.factorial : ℂ) = 1 + (x : ℂ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hs, ← Complex.ofReal_exp] at h
  have hr : ‖(↑(exp x - (1 + x)) : ℂ)‖ ≤ ‖(x : ℂ)‖ ^ 2 * exp ‖(x : ℂ)‖ := by
    rw [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one]
    exact h
  simpa only [← sub_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hr

/-- In logarithmic coordinates the graph of
`log (x ^ b * exp (-c * x ^ p))` lies below its tangent at any positive x.
The exponent p need not have a prescribed sign. -/
theorem rpow_mul_exp_neg_rpow_le_tangent {x y c : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hc : 0 ≤ c) (b p : ℝ) :
    y ^ b * exp (-c * y ^ p) ≤
      x ^ b * exp (-c * x ^ p) * exp ((b - p * c * x ^ p) * (log y - log x)) := by
  have hxp := rpow_pos_of_pos hx p
  have hyp := rpow_pos_of_pos hy p
  have h := log_le_sub_one_of_pos (div_pos hyp hxp)
  rw [log_div hyp.ne' hxp.ne', log_rpow hy, log_rpow hx] at h
  have h₁ := mul_le_mul_of_nonneg_right h (mul_nonneg hc hxp.le)
  rw [sub_mul (y ^ p / x ^ p), mul_left_comm (y ^ p / x ^ p), div_mul_cancel₀ _ hxp.ne'] at h₁
  rw [rpow_def_of_pos hy b, rpow_def_of_pos hx b, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  linarith only [h₁]

/-- A power times a decaying exponential decreases after its maximum.
The threshold can be checked directly at the left endpoint. -/
theorem rpow_mul_exp_neg_rpow_le_of_le {x y b c p : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hc : 0 ≤ c) (hb : b ≤ p * c * x ^ p) :
    y ^ b * exp (-c * y ^ p) ≤ x ^ b * exp (-c * x ^ p) := by
  refine (rpow_mul_exp_neg_rpow_le_tangent hx (hx.trans_le hxy) hc b p).trans ?_
  exact mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb)
      (sub_nonneg.mpr (log_le_log hx hxy))))

/-- The maximum of a nonnegative power with exponential damping is attained
at the exponent divided by the damping rate. -/
theorem rpow_mul_exp_neg_le {μ c y : ℝ} (hμ : 0 ≤ μ) (hc : 0 < c) (hy : 0 ≤ y) :
    y ^ μ * exp (-(c * y)) ≤ (μ / c) ^ μ * exp (-μ) := by
  rcases hμ.eq_or_lt with rfl | hμ'
  · simpa only [rpow_zero, one_mul, neg_zero, exp_zero, exp_le_one_iff] using
      (neg_nonpos.mpr (mul_nonneg hc.le hy))
  rcases hy.eq_or_lt with rfl | hy'
  · rw [zero_rpow hμ'.ne', zero_mul]
    positivity
  simpa only [rpow_one, one_mul, neg_mul, mul_div_cancel₀ _ hc.ne', sub_self,
    zero_mul, exp_zero, mul_one] using
    rpow_mul_exp_neg_rpow_le_tangent (div_pos hμ' hc) hy' hc.le μ 1

theorem pow_mul_exp_neg_mul_le (k : ℕ) {c y : ℝ} (hc : 0 < c) (hy : 0 ≤ y) :
    y ^ k * exp (-(c * y)) ≤ (k / c : ℝ) ^ k * exp (-(k : ℝ)) := by
  simpa only [rpow_natCast] using
    rpow_mul_exp_neg_le (Nat.cast_nonneg k) hc hy

/-- A lower bound on x by a nonnegative multiple of t turns a single
estimate of exp(-t) into a bound for every argument in the tail. -/
theorem exp_neg_le_rpow {x t y a : ℝ} (hy : 0 ≤ y) (hyx : y * t ≤ x)
    (ha : exp (-t) ≤ a) : exp (-x) ≤ a ^ y := by
  calc
    _ ≤ exp (-(y * t)) := exp_le_exp.mpr (neg_le_neg hyx)
    _ = exp (-t) ^ y := by rw [← exp_mul, neg_mul, mul_comm]
    _ ≤ _ := rpow_le_rpow (exp_pos _).le ha hy

theorem exp_neg_le_pow_of_mul_le {x t c : ℝ} (n : ℕ)
    (hc : exp (-t) ≤ c) (hx : n * t ≤ x) : exp (-x) ≤ c ^ n := by
  simpa only [rpow_natCast] using exp_neg_le_rpow (Nat.cast_nonneg _) hx hc

/-- An integer-power certificate for a negative rational multiple of a logarithm. -/
theorem exp_neg_mul_log_div_lt (p q : ℕ) {x c : ℝ} (hx : 0 < x) (hc : 0 ≤ c)
    (hq : q ≠ 0) (h : 1 < x ^ p * c ^ q) : exp (-(p * log x / q)) < c := by
  apply lt_of_pow_lt_pow_left₀ q hc
  rw [← exp_nat_mul, mul_neg, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hq),
    exp_neg, exp_nat_mul, exp_log hx]
  exact (inv_lt_iff_one_lt_mul₀ (pow_pos hx p)).2 (by rwa [mul_comm])

/-- Decimal certificates for exp(-x) only need integer powers.
For n/d ≤ x it suffices to check (0.3678794412)^n < c^d. -/
theorem exp_neg_lt_of_pow_lt (n d : ℕ) {x c : ℝ} (hc : 0 ≤ c)
    (hx : (n : ℝ) ≤ d * x) (h : (0.3678794412 : ℝ) ^ n < c ^ d) :
    exp (-x) < c := by
  apply lt_of_pow_lt_pow_left₀ d hc
  refine lt_of_le_of_lt ?_ h
  rw [← exp_nat_mul, mul_neg]
  exact exp_neg_le_pow_of_mul_le n exp_neg_one_lt_d9.le (by simpa using hx)

/-- Uniform control of all arguments in the tail by one integer power. -/
theorem exp_neg_lt_one_e_neg_100 {x : ℝ} (hx : 231 ≤ x) : exp (-x) < 1e-100 :=
  exp_neg_lt_of_pow_lt 231 1 (by norm_num) (by simpa using hx) (by norm_num)

/-- The diagonal Padé approximant of order three bounds the exponential from above.
The derivative of the logarithmic error has numerator exactly x⁶. -/
theorem exp_le_pade {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 3) :
    exp x ≤ (120 + 60*x + 12*x^2 + x^3) / (120 - 60*x + 12*x^2 - x^3) := by
  rcases hx.eq_or_lt with rfl | hx
  · norm_num
  let p (t : ℝ) := 120 + 60*t + 12*t^2 + t^3
  let q (t : ℝ) := 120 - 60*t + 12*t^2 - t^3
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 < p t := by unfold p; positivity
  have hq (t : ℝ) (ht : t ≤ 3) : 0 < q t := by
    have hd : 0 ≤ 3 - t := sub_nonneg.mpr ht
    rw [show q t = 21 + 15*(3-t) + 3*(3-t)^2 + (3-t)^3 by unfold q; ring]
    positivity
  let f (t : ℝ) := log (p t) - log (q t) - t
  let g (t : ℝ) := t^6 / (p t * q t)
  have hd (t : ℝ) (ht : t ∈ Set.Icc 0 x) : HasDerivAt f (g t) t := by
    have h := hasDerivAt_id' t
    have dp : HasDerivAt p (60 + 24*t + 3*t^2) t := by
      convert! (((h.const_mul 60).const_add 120).add ((h.pow 2).const_mul 12)).add (h.pow 3)
        using 1
      ring
    have dq : HasDerivAt q (-60 + 24*t - 3*t^2) t := by
      convert! (((h.const_mul 60).const_sub 120).add ((h.pow 2).const_mul 12)).sub (h.pow 3)
        using 1
      ring
    have hpt := hp t ht.1
    have hqt := hq t (ht.2.trans hx')
    convert! ((dp.log hpt.ne').sub (dq.log hqt.ne')).sub h using 1
    unfold g
    field_simp
    unfold p q
    ring
  have hf : 0 < f x := pos_of_pos_deriv hx (by simp [f, p, q]) hd fun t ht ↦
    div_pos (pow_pos ht.1 _) (mul_pos (hp _ ht.1.le) (hq _ (ht.2.le.trans hx')))
  have hp' := hp x hx.le
  have hq' := hq x hx'
  change exp x ≤ p x / q x
  rw [← le_log_iff_exp_le (div_pos hp' hq'), log_div hp'.ne' hq'.ne']
  exact (sub_pos.mp hf).le

/-- Range reduction for a large exponent, with an exact rational upper endpoint. -/
theorem exp_le_pade_pow (n : ℕ) {x t : ℝ} (hx : x ≤ n * t) (ht : 0 ≤ t) (ht' : t ≤ 3) :
    exp x ≤ ((120 + 60*t + 12*t^2 + t^3) / (120 - 60*t + 12*t^2 - t^3)) ^ n := by
  refine (exp_le_exp.mpr hx).trans ?_
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (exp_le_pade ht ht') n

end Real

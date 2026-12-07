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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The real exponential power series

For every real `x`, the series with terms `x^n / n!` converges absolutely
and sums to `exp x`. Its value at zero is one, and differentiating the sum
recovers the sum itself. Evaluating at one gives Euler's number as the sum
of the reciprocal factorials. A signed quadratic bound controls the exponential
when the argument has absolute value less than three.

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
    have hf : 0 ≤ (Nat.factorial n : ℝ) := by positivity
    simp [Real.norm_eq_abs, abs_of_nonneg hf]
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

end Real

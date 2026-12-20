/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Taylor remainders for the complex exponential

The Taylor truncations of `exp (i t)` for real `t` have a remainder of norm
at most `|t|^n / n!` after `n` terms. Integrating the derivative of the
successor remainder over a rescaled unit interval gives the recursion used for
this estimate. A separate limit theorem shows that if `a n → w` in `ℂ`,
then `n * (exp (a n / n) - 1) → w`.
-/

public section

namespace Complex

/-- The Taylor polynomial of `t ↦ exp (i t)` truncated after `n` terms. -/
noncomputable def expMulITaylor (n : ℕ) (t : ℝ) : ℂ :=
  Finset.sum (Finset.range n) fun m ↦ ((Complex.I * (t : ℂ)) ^ m) / (m.factorial : ℂ)

/-- The remainder after truncating the Taylor series of `exp (i t)` after
`n` terms. -/
noncomputable def expMulIRemainder (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ)) - expMulITaylor n t

/-- The next Taylor polynomial is obtained by adding the next monomial. -/
lemma expMulITaylor_succ (n : ℕ) (t : ℝ) :
    expMulITaylor (n + 1) t =
      expMulITaylor n t + ((Complex.I * (t : ℂ)) ^ n) / (n.factorial : ℂ) := by
  -- Split off the last Taylor coefficient to get a stable recursive normal form.
  simp [expMulITaylor, Finset.sum_range_succ]

/-- Over `ℂ`, the factor from the power rule cancels one factor in
`(n + 1)!`. -/
private lemma succ_natCast_mul_factorial_inv (n : ℕ) :
    (n + 1 : ℂ) * (((n + 1).factorial : ℂ)⁻¹) = ((n.factorial : ℂ)⁻¹) := by
  -- Expand `(n + 1)! = (n + 1) * n!` and clear the nonzero denominator.
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp [Nat.cast_ne_zero]
  norm_num

/-- The `(n+1)`st Taylor monomial differentiates to `I` times the `n`th
Taylor monomial. -/
private lemma hasDerivAt_expMulITaylorTerm_succ (n : ℕ) (t : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ ((Complex.I * (x : ℂ)) ^ (n + 1)) / ((n + 1).factorial : ℂ))
      (Complex.I * (((Complex.I * (t : ℂ)) ^ n) / (n.factorial : ℂ))) t := by
  -- Differentiate the linear phase `x ↦ I * x`, then the power, then simplify the factorial.
  have hlin : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ)) Complex.I t := by
    simpa only [id_eq, Complex.ofReal_one, mul_one] using!
      ((hasDerivAt_id t).ofReal_comp.const_mul Complex.I)
  have hpow := (hlin.pow (n + 1)).div_const (((n + 1).factorial : ℂ))
  simpa [div_eq_mul_inv, succ_natCast_mul_factorial_inv, mul_assoc, mul_left_comm, mul_comm]
    using hpow

/-- The derivative of the truncated Taylor polynomial is `I` times the
previous truncation. -/
lemma expMulITaylor_hasDerivAt_succ (n : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ expMulITaylor (n + 1) x) (Complex.I * expMulITaylor n t) t := by
  induction n with
  | zero =>
      -- The first Taylor polynomial is constant, so its derivative vanishes.
      simpa [expMulITaylor] using (hasDerivAt_const t (c := (1 : ℂ)))
  | succ n ih =>
      -- Differentiate the recursive decomposition termwise.
      simp only [expMulITaylor_succ (n + 1), expMulITaylor_succ n t, mul_add]
      exact ih.add (hasDerivAt_expMulITaylorTerm_succ n t)

/-- Every positive Taylor truncation evaluated at `0` equals `1`. -/
lemma expMulITaylor_succ_zero (n : ℕ) : expMulITaylor (n + 1) 0 = 1 := by
  induction n with
  | zero =>
      -- The first truncation keeps only the constant coefficient.
      simp [expMulITaylor]
  | succ n ih =>
      -- Higher-order monomials vanish at `0`, so the truncation value stays equal to `1`.
      rw [expMulITaylor_succ, ih]
      simp

/-- The remainder at `0` vanishes after at least one Taylor term. -/
lemma expMulIRemainder_succ_zero (n : ℕ) : expMulIRemainder (n + 1) 0 = 0 := by
  -- At `t = 0`, the exponential and the first Taylor coefficient are both `1`.
  rw [expMulIRemainder, expMulITaylor_succ_zero]
  simp

/-- The named remainder varies continuously with the real phase. -/
lemma continuous_expMulIRemainder (n : ℕ) : Continuous (fun t : ℝ ↦ expMulIRemainder n t) := by
  -- Expand the named remainder once, prove continuity structurally, and reuse this interface.
  simpa [expMulIRemainder, expMulITaylor] using
    (show Continuous
      (fun t : ℝ ↦
        Complex.exp (Complex.I * (t : ℂ)) -
          Finset.sum (Finset.range n)
            (fun m ↦ ((Complex.I * (t : ℂ)) ^ m) / (m.factorial : ℂ))) from by
        fun_prop)

/-- The derivative of the `(n+1)`st remainder is `I` times the `n`th
remainder. -/
lemma expMulIRemainder_hasDerivAt_succ (n : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ expMulIRemainder (n + 1) x) (Complex.I * expMulIRemainder n t) t := by
  -- Differentiate the exponential term and the Taylor polynomial separately.
  have hlin : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ)) Complex.I t := by
    simpa only [id_eq, Complex.ofReal_one, mul_one] using!
      ((hasDerivAt_id t).ofReal_comp.const_mul Complex.I)
  have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)))
      (Complex.exp (Complex.I * (t : ℂ)) * Complex.I) t := by
    simpa using hlin.cexp
  simpa [expMulIRemainder, mul_sub, mul_comm, mul_left_comm, mul_assoc] using
    hexp.fun_sub (expMulITaylor_hasDerivAt_succ n t)

/-- The successor remainder is the unit-interval integral of the previous
remainder along the ray `s ↦ s t`. -/
lemma expMulIRemainder_eq_unitIntervalIntegral_succ (n : ℕ) (t : ℝ) :
    expMulIRemainder (n + 1) t =
      t • ∫ s in (0 : ℝ)..1, Complex.I * expMulIRemainder n (s * t) := by
  -- Apply the unit-interval FTC to the remainder along the segment from `0` to `t`.
  have hcont : ContinuousOn
      (fun s : ℝ ↦ Complex.I * expMulIRemainder n (s * t)) (Set.Icc 0 1) := by
    -- Reuse the continuity of the named remainder instead of unfolding the whole finite sum here.
    exact (Continuous.continuousOn <|
      continuous_const.mul <|
        (continuous_expMulIRemainder n).comp (continuous_id.mul continuous_const))
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ expMulIRemainder (n + 1) x)
        (Complex.I * expMulIRemainder n (s * t)) (s * t) := by
    intro s hs
    simpa using expMulIRemainder_hasDerivAt_succ n (s * t)
  have hFTC := intervalIntegral.integral_unitInterval_deriv_eq_sub
    (z₀ := (0 : ℝ)) (z₁ := t) (f := fun x : ℝ ↦ expMulIRemainder (n + 1) x)
    (f' := fun x : ℝ ↦ Complex.I * expMulIRemainder n x)
    (by simpa [zero_add, smul_eq_mul] using hcont)
    (by
      intro s hs
      simpa [zero_add, smul_eq_mul] using hderiv s hs)
  simpa only [zero_add, smul_eq_mul, expMulIRemainder_succ_zero, sub_zero] using hFTC.symm

/-- The Taylor remainder of `exp (i t)` is bounded by `|t| ^ n / n!`. -/
lemma norm_expMulIRemainder_le (n : ℕ) (t : ℝ) :
    ‖expMulIRemainder n t‖ ≤ |t| ^ n / (n.factorial : ℝ) := by
  induction n generalizing t with
  | zero =>
      -- The zeroth remainder is just `exp (i t)`, which has norm `1`.
      simp [expMulIRemainder, expMulITaylor, Complex.norm_exp_I_mul_ofReal t]
  | succ n ih =>
      -- Rewrite the successor remainder as a unit-interval integral and estimate it by induction.
      have hmajorant :
          IntervalIntegrable (fun s : ℝ ↦ (|t| ^ n / (n.factorial : ℝ)) * s ^ n)
            MeasureTheory.volume 0 1 := by
        -- The scalar majorant is a continuous polynomial on the unit interval.
        exact Continuous.intervalIntegrable (by fun_prop) 0 1
      rw [expMulIRemainder_eq_unitIntervalIntegral_succ]
      calc
        ‖t • ∫ s in (0 : ℝ)..1, Complex.I * expMulIRemainder n (s * t)‖
            = |t| * ‖∫ s in (0 : ℝ)..1, Complex.I * expMulIRemainder n (s * t)‖ := by
                rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |t| * ∫ s in (0 : ℝ)..1, (|t| ^ n / (n.factorial : ℝ)) * s ^ n := by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
              refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hmajorant
              filter_upwards with s hs
              -- The inductive estimate controls the integrand at each point of the segment.
              have hs_nonneg : 0 ≤ s := hs.1.le
              calc
                ‖Complex.I * expMulIRemainder n (s * t)‖ = ‖expMulIRemainder n (s * t)‖ := by
                  rw [norm_mul, Complex.norm_I, one_mul]
                _ ≤ |s * t| ^ n / (n.factorial : ℝ) := ih (s * t)
                _ = (|t| ^ n / (n.factorial : ℝ)) * s ^ n := by
                    rw [abs_mul, abs_of_nonneg hs_nonneg, mul_pow, div_eq_mul_inv]
                    ring
        _ = |t| * ((|t| ^ n / (n.factorial : ℝ)) * (∫ s in (0 : ℝ)..1, s ^ n)) := by
              rw [intervalIntegral.integral_const_mul]
        _ = |t| * ((|t| ^ n / (n.factorial : ℝ)) * ((1 : ℝ) / (n + 1))) := by
              rw [integral_pow]
              simp
        _ = |t| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
              have hn1 : (n + 1 : ℝ) ≠ 0 := ne_of_gt (by positivity)
              have hfact : (n.factorial : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
              rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, div_eq_mul_inv]
              field_simp [hn1, hfact]
              rw [Nat.cast_add, Nat.cast_one]

open Filter in
open scoped Topology in
/-- If `a n → w`, then the scaled exponential increments
`n * (exp (a n / n) - 1)` converge to `w`. -/
theorem tendsto_nat_mul_exp_div_sub_one
    {a : ℕ → ℂ} {w : ℂ}
    (ha : Tendsto a atTop (𝓝 w)) :
    Tendsto (fun n : ℕ ↦ (n : ℂ) * (Complex.exp (a n / (n : ℂ)) - 1)) atTop (𝓝 w) := by
  have hboundEventually : ∀ᶠ n : ℕ in atTop, ‖a n‖ ≤ ‖w‖ + 1 := by
    have hcloseEventually :
        ∀ᶠ n : ℕ in atTop, ‖a n - w‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using
        ha.eventually (Metric.ball_mem_nhds w zero_lt_one)
    filter_upwards [hcloseEventually] with n hn
    calc
      ‖a n‖ = ‖(a n - w) + w‖ := by ring_nf
      _ ≤ ‖a n - w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ ‖w‖ + 1 := by nlinarith
  let N : ℕ := max 1 (Nat.ceil (‖w‖ + 1))
  have hbound :
      ∀ᶠ n : ℕ in atTop,
        ‖(n : ℂ) * (Complex.exp (a n / (n : ℂ)) - 1) - a n‖ ≤ (‖w‖ + 1) ^ 2 / n := by
    filter_upwards [Filter.eventually_ge_atTop N, Filter.eventually_gt_atTop 0, hboundEventually]
      with n hnN hn0 hna
    have hn0C : (n : ℂ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hn0
    have hn0R : (n : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hn0
    have hnpos : (0 : ℝ) < n := by
      exact_mod_cast hn0
    have hwle : ‖w‖ + 1 ≤ n := by
      have hceil : ‖w‖ + 1 ≤ Nat.ceil (‖w‖ + 1) := Nat.le_ceil _
      have hceilN : (Nat.ceil (‖w‖ + 1) : ℝ) ≤ N := by
        exact_mod_cast le_max_right 1 (Nat.ceil (‖w‖ + 1))
      have hNn : (N : ℝ) ≤ n := by
        exact_mod_cast hnN
      exact le_trans hceil (le_trans hceilN hNn)
    have hnormDiv : ‖a n / (n : ℂ)‖ = ‖a n‖ / n := by
      rw [norm_div, Complex.norm_natCast]
    have hsmall : ‖a n / (n : ℂ)‖ ≤ 1 := by
      rw [hnormDiv]
      have hdiv :
          ‖a n‖ / (n : ℝ) ≤ (‖w‖ + 1) / n := by
        exact div_le_div_of_nonneg_right hna hnpos.le
      have hdiv' :
          (‖w‖ + 1) / (n : ℝ) ≤ (n : ℝ) / n := by
        exact div_le_div_of_nonneg_right hwle hnpos.le
      exact le_trans hdiv (by simpa [hn0R] using hdiv')
    have hrew :
        (n : ℂ) * (Complex.exp (a n / (n : ℂ)) - 1) - a n =
          (n : ℂ) * (Complex.exp (a n / (n : ℂ)) - 1 - a n / (n : ℂ)) := by
      field_simp [hn0C]
    have hstep :
        ‖(n : ℂ) * (Complex.exp (a n / (n : ℂ)) - 1) - a n‖ ≤ ‖a n‖ ^ 2 / n := by
      rw [hrew, norm_mul]
      calc
        ‖(n : ℂ)‖ * ‖Complex.exp (a n / (n : ℂ)) - 1 - a n / (n : ℂ)‖
            ≤ ‖(n : ℂ)‖ * ‖a n / (n : ℂ)‖ ^ 2 := by
              exact mul_le_mul_of_nonneg_left
                (Complex.norm_exp_sub_one_sub_id_le hsmall) (norm_nonneg _)
        _ = (n : ℝ) * (‖a n‖ / n) ^ 2 := by rw [Complex.norm_natCast, hnormDiv]
        _ = ‖a n‖ ^ 2 / n := by
              field_simp [hn0R]
    calc
      ‖(n : ℂ) * (Complex.exp (a n / (n : ℂ)) - 1) - a n‖ ≤ ‖a n‖ ^ 2 / n := hstep
      _ ≤ (‖w‖ + 1) ^ 2 / n := by
            have hsquare : ‖a n‖ ^ 2 ≤ (‖w‖ + 1) ^ 2 := by
              nlinarith [hna, norm_nonneg (a n)]
            exact div_le_div_of_nonneg_right hsquare hnpos.le
  have hzero :
      Tendsto (fun n : ℕ ↦ (‖w‖ + 1) ^ 2 / n) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
      exact tendsto_inv_atTop_nhds_zero_nat
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (‖w‖ + 1) ^ 2) atTop
        (𝓝 ((‖w‖ + 1) ^ 2))).mul hinv
  have hdiff :
      Tendsto
        (fun n : ℕ ↦ ‖(n : ℂ) * (Complex.exp (a n / (n : ℂ)) - 1) - a n‖)
        atTop
        (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      hbound hzero
  have hdiffZero :
      Tendsto
        (fun n : ℕ ↦ (n : ℂ) * (Complex.exp (a n / (n : ℂ)) - 1) - a n)
        atTop
        (𝓝 0) := by
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hdiff
  -- Proof comment: the exponential remainder is `o(1)` after scaling by `n`, so adding back the
  -- convergent main term `a n` gives the claimed limit.
  have hsum := hdiffZero.add ha
  simpa [zero_add] using hsum

end Complex

open Complex

/-- For `t ∈ ℝ` and `n ∈ ℕ`, the remainder after truncating the Taylor series of
`exp (i t)` at order `n - 1` is bounded by `|t| ^ n / n!`. -/
theorem norm_exp_mul_I_sub_taylor_sum_le (t : ℝ) (n : ℕ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) -
        Finset.sum (Finset.range n) (fun m ↦ (((t : ℂ) * Complex.I) ^ m) / m.factorial)‖ ≤
      |t| ^ n / n.factorial := by
  -- Repackage the target as the norm bound for the named remainder.
  simpa [expMulIRemainder, expMulITaylor, mul_comm] using norm_expMulIRemainder_le n t

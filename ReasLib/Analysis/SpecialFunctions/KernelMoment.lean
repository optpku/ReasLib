/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
-/

module

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Moments of a power-law kernel

For the kernel `u^s / (1 + u^p)^j`, the module defines the moment integral
over the positive half-line and the finite and infinite uniform-grid
quadrature sums. The samples are taken at positive multiples of the step size.

The kernel is nonnegative on positive inputs and is bounded above by `u^s`.
When `p > 0`, the sharper bound `u^(s - jp)` holds for `u ≥ 1`. The module
also gives the derivative at positive arguments, monotonicity for `s ≤ 0`,
and continuity at zero for positive `p` and `s`.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 7.
-/

public section

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace KernelMoment

/-- The real power-law kernel `u ↦ u^s / (1 + u^p)^j`. -/
@[expose]
def integrand (p : ℝ) (j : ℕ) (s u : ℝ) : ℝ :=
  u ^ s / (1 + u ^ p) ^ j

/-- The pointwise formula for the real power-law kernel. -/
@[simp]
theorem integrand_def (p : ℝ) (j : ℕ) (s u : ℝ) :
    integrand p j s u = u ^ s / (1 + u ^ p) ^ j := rfl

/-- The uniform-grid quadrature with real step `h`, given by `h` times the sum of
the kernel sampled at `k * h` for `1 ≤ k ≤ n`. -/
@[expose]
def quadratureSum (p : ℝ) (j : ℕ) (s : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  h * Finset.sum (Finset.Icc 1 n) (fun k ↦ integrand p j s ((k : ℝ) * h))

/-- The finite quadrature is the step size times the sum over the grid
indices from `1` through `n`. -/
@[simp]
theorem quadratureSum_def (p : ℝ) (j : ℕ) (s : ℝ) (n : ℕ) (h : ℝ) :
    quadratureSum p j s n h =
      h * Finset.sum (Finset.Icc 1 n) (fun k ↦ integrand p j s ((k : ℝ) * h)) := rfl

/-- The totalized infinite sum of the kernel sampled at `(k + 1) * h` for
natural numbers `k`, with each term weighted by the real step `h`. -/
@[expose]
def quadratureSeries (p : ℝ) (j : ℕ) (s h : ℝ) : ℝ :=
  tsum (fun k : ℕ ↦ h * integrand p j s (((k + 1 : ℕ) : ℝ) * h))

/-- The infinite quadrature is the totalized sum of the weighted grid
samples indexed by the successor of each natural number. -/
@[simp]
theorem quadratureSeries_def (p : ℝ) (j : ℕ) (s h : ℝ) :
    quadratureSeries p j s h =
      tsum (fun k : ℕ ↦ h * integrand p j s (((k + 1 : ℕ) : ℝ) * h)) := rfl

/-- The totalized Bochner integral `∫_0^∞ u^s / (1 + u^p)^j du`, taken against
Lebesgue measure restricted to the positive real half-line. -/
@[expose]
def integral (p : ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  MeasureTheory.integral (Measure.restrict volume (Set.Ioi (0 : ℝ))) (fun u ↦ integrand p j s u)

/-- The kernel moment is the Bochner integral of the kernel with respect
to Lebesgue measure restricted to the positive real half-line. -/
@[simp]
theorem integral_def (p : ℝ) (j : ℕ) (s : ℝ) :
    integral p j s =
      MeasureTheory.integral (Measure.restrict volume (Set.Ioi (0 : ℝ)))
        (fun u ↦ integrand p j s u) := rfl

/-- Summing over `Finset.Icc 1 n` agrees with summing over
`Finset.range n` after the index shift `k ↦ k + 1`. -/
private lemma sum_Icc_one_eq_sumRangeShift {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.range n, f (k + 1)
  | n => by
      -- Rewrite the closed interval as a half-open interval, then shift it to a range sum.
      rw [← Finset.Ico_add_one_right_eq_Icc]
      rw [Finset.sum_Ico_eq_sum_range]
      simp [Nat.add_comm]

/-- The finite quadrature sum is the length-`n` prefix of the weighted successor-index series. -/
lemma quadratureSum_eq_sumRangeSeries (p : ℝ) (j : ℕ) (s : ℝ) (n : ℕ) (h : ℝ) :
    quadratureSum p j s n h =
      ∑ k ∈ Finset.range n, h * integrand p j s (((k + 1 : ℕ) : ℝ) * h) := by
  -- Normalize the finite quadrature sum to the same shifted indexing used by the infinite series.
  rw [quadratureSum_def, Finset.mul_sum, sum_Icc_one_eq_sumRangeShift]

/-- For `p > 0` and `u ≥ 1`, the kernel is bounded above by `u ^ (s - jp)`. -/
lemma integrand_le_rpow_tail {p s u : ℝ} {j : ℕ}
    (hp : 0 < p) (hu : 1 ≤ u) :
    integrand p j s u ≤ u ^ (s - (j : ℝ) * p) := by
  -- The denominator dominates `(u ^ p)^j` because `u ^ p ≥ 1` on `u ≥ 1`.
  have hu_nonneg : 0 ≤ u := le_trans (by norm_num) hu
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hpu_one : 1 ≤ u ^ p := by
    simpa using Real.rpow_le_rpow (show 0 ≤ (1 : ℝ) by norm_num) hu hp.le
  have hpu_nonneg : 0 ≤ u ^ p := Real.rpow_nonneg hu_nonneg p
  have hden_le : (u ^ p) ^ j ≤ (1 + u ^ p) ^ j := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) j
  have hden_pos : 0 < (u ^ p) ^ j := by
    exact pow_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hu) p) j
  have hnum_nonneg : 0 ≤ u ^ s := Real.rpow_nonneg hu_nonneg s
  have hdiv :
      u ^ s / (1 + u ^ p) ^ j ≤ u ^ s / (u ^ p) ^ j := by
    exact div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
  -- Finally collapse the powers in the denominator into the exponent shift `s - jp`.
  calc
    integrand p j s u = u ^ s / (1 + u ^ p) ^ j := by rw [integrand_def]
    _ ≤ u ^ s / (u ^ p) ^ j := hdiv
    _ = u ^ s / u ^ ((j : ℝ) * p) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hu_nonneg]
          congr 1
          ring
    _ = u ^ (s - (j : ℝ) * p) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hu_nonneg, ← Real.rpow_add hu_pos]
          congr 1

/-- The kernel integrand is nonnegative on `(0, ∞)`. -/
lemma integrand_nonneg {p s u : ℝ} {j : ℕ} (hu : 0 < u) :
    0 ≤ integrand p j s u := by
  -- Both the real power and the denominator are nonnegative on positive inputs.
  rw [integrand_def]
  refine div_nonneg ?_ ?_
  · exact Real.rpow_nonneg hu.le s
  · exact pow_nonneg (by positivity) j

/-- On `(0, ∞)` the kernel integrand is bounded above by `u ^ s`
because its denominator is at least `1`. -/
lemma integrand_le_rpow_local {p s u : ℝ} {j : ℕ} (hu : 0 < u) :
    integrand p j s u ≤ u ^ s := by
  -- Drop the denominator using the elementary lower bound `(1 + u^p)^j ≥ 1`.
  rw [integrand_def]
  have hnum_nonneg : 0 ≤ u ^ s := Real.rpow_nonneg hu.le s
  have hden_ge_one : 1 ≤ (1 + u ^ p) ^ j := by
    have hbase : 1 ≤ 1 + u ^ p := by
      linarith [Real.rpow_nonneg hu.le p]
    simpa using
      (pow_le_pow_left₀ (by positivity : 0 ≤ (1 : ℝ)) hbase j : (1 : ℝ) ^ j ≤ (1 + u ^ p) ^ j)
  simpa using div_le_self hnum_nonneg hden_ge_one

/-- For `p > 0` and `s ≤ 0`, the kernel is antitone on `(0, ∞)`. -/
lemma integrandAntitoneOn_Ioi_nonpos {p s : ℝ} {j : ℕ}
    (hp : 0 < p) (hsUpper : s ≤ 0) :
    AntitoneOn (integrand p j s) (Set.Ioi 0) := by
  -- The numerator `u^s` is antitone and the denominator `(1 + u^p)^j` is monotone increasing.
  intro u hu v hv huv
  have hnum : v ^ s ≤ u ^ s :=
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos hsUpper) hu hv huv
  have hpow : u ^ p ≤ v ^ p :=
    Real.rpow_le_rpow hu.le huv hp.le
  have hden :
      (1 + u ^ p) ^ j ≤ (1 + v ^ p) ^ j := by
    have hbase_nonneg : 0 ≤ 1 + u ^ p := by
      linarith [Real.rpow_nonneg hu.le p]
    exact pow_le_pow_left₀ hbase_nonneg (by linarith [hpow]) j
  have hnum_nonneg : 0 ≤ u ^ s := Real.rpow_nonneg hu.le s
  have hbaseu_pos : 0 < 1 + u ^ p := by
    have hbaseu_ge_one : 1 ≤ 1 + u ^ p := by
      linarith [Real.rpow_nonneg hu.le p]
    exact lt_of_lt_of_le zero_lt_one hbaseu_ge_one
  have hbasev_pos : 0 < 1 + v ^ p := by
    have hbasev_ge_one : 1 ≤ 1 + v ^ p := by
      linarith [Real.rpow_nonneg hv.le p]
    exact lt_of_lt_of_le zero_lt_one hbasev_ge_one
  have hdenu_pos : 0 < (1 + u ^ p) ^ j := pow_pos hbaseu_pos j
  have hdenv_nonneg : 0 ≤ (1 + v ^ p) ^ j := (pow_nonneg hbasev_pos.le j)
  calc
    integrand p j s v = v ^ s / (1 + v ^ p) ^ j := by rw [integrand_def]
    _ ≤ u ^ s / (1 + v ^ p) ^ j := by
          exact div_le_div_of_nonneg_right hnum hdenv_nonneg
    _ ≤ u ^ s / (1 + u ^ p) ^ j := by
          exact div_le_div_of_nonneg_left hnum_nonneg hdenu_pos hden
    _ = integrand p j s u := by rw [integrand_def]

/-- The closed real-power formula for the derivative of the kernel at positive arguments. -/
@[expose] noncomputable def integrandDeriv (p : ℝ) (j : ℕ) (s u : ℝ) : ℝ :=
  u ^ (s - 1) * (s + (s - (j : ℝ) * p) * u ^ p) / (1 + u ^ p) ^ (j + 1)

/-- The pointwise closed formula for the kernel derivative expression. -/
@[simp] theorem integrandDeriv_def (p : ℝ) (j : ℕ) (s u : ℝ) :
    integrandDeriv p j s u =
      u ^ (s - 1) * (s + (s - (j : ℝ) * p) * u ^ p) / (1 + u ^ p) ^ (j + 1) := rfl

/-- For positive `p` and `s`, the kernel is continuous at the origin. -/
lemma integrandContinuousAt_zero_pos {p s : ℝ} {j : ℕ} (hp : 0 < p) (hs : 0 < s) :
    ContinuousAt (fun u : ℝ ↦ integrand p j s u) 0 := by
  -- The numerator `u^s` is continuous at `0`, while the denominator stays positive there.
  have hnum :
      ContinuousAt (fun u : ℝ ↦ u ^ s) 0 :=
    Real.continuousAt_rpow_const 0 s (Or.inr hs.le)
  have hpow :
      ContinuousAt (fun u : ℝ ↦ u ^ p) 0 :=
    Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
  have hden :
      ContinuousAt (fun u : ℝ ↦ (1 + u ^ p) ^ j) 0 := (hpow.const_add 1).pow j
  have hden_ne : (1 + (0 : ℝ) ^ p) ^ j ≠ 0 := by
    have hzero : (0 : ℝ) ^ p = 0 := by
      rw [Real.zero_rpow (by linarith : p ≠ 0)]
    have : 0 < (1 + (0 : ℝ) ^ p) ^ j := by
      simp [hzero]
    exact this.ne'
  have hquot :
      ContinuousAt (fun u : ℝ ↦ u ^ s / (1 + u ^ p) ^ j) 0 :=
    hnum.div hden hden_ne
  simpa [integrand_def] using hquot

/-- At positive arguments the kernel derivative expression splits into two weighted real-power quotients. -/
lemma integrandDeriv_eq_split {p s u : ℝ} {j : ℕ} (hu : 0 < u) :
    integrandDeriv p j s u =
      s * u ^ (s - 1) / (1 + u ^ p) ^ j -
        ((j : ℝ) * p) * u ^ (s + p - 1) / (1 + u ^ p) ^ (j + 1) := by
  -- Normalize the closed derivative formula once, so later proofs can reuse the stable split form.
  simp [integrandDeriv_def, div_eq_mul_inv, sub_eq_add_neg, Real.rpow_add hu]
  field_simp [hu.ne']
  ring_nf

/-- At positive inputs the quotient-rule expression equals the closed formula for the kernel derivative. -/
private lemma integrandDeriv_eq_quotientRule {p s u : ℝ} {j : ℕ} (hu : 0 < u) :
    ((s * u ^ (s - 1)) * (1 + u ^ p) ^ j -
        u ^ s * ((j : ℝ) * (1 + u ^ p) ^ (j - 1) * (p * u ^ (p - 1)))) /
      ((1 + u ^ p) ^ j) ^ 2 =
      integrandDeriv p j s u := by
  -- Reduce the raw quotient-rule expression to the stable split form first, then reuse the
  -- public closed derivative formula.
  have hden_pos : 0 < 1 + u ^ p := by
    linarith [Real.rpow_nonneg hu.le p]
  cases j with
  | zero =>
      rw [integrandDeriv_def]
      field_simp [hu.ne', hden_pos.ne']
      ring_nf
  | succ k =>
      have hrpow : u ^ s * u ^ (p - 1) = u ^ (s + p - 1) := by
        rw [← Real.rpow_add hu]
        congr 1
        ring
      have hrpow' :
          u ^ s * ↑(k + 1) * (1 + u ^ p) ^ k * p * u ^ (p - 1) =
            ↑(k + 1) * p * u ^ (s + p - 1) * (1 + u ^ p) ^ k := by
        calc
          u ^ s * ↑(k + 1) * (1 + u ^ p) ^ k * p * u ^ (p - 1)
              = ↑(k + 1) * p * (u ^ s * u ^ (p - 1)) * (1 + u ^ p) ^ k := by
                  ring
          _ = ↑(k + 1) * p * u ^ (s + p - 1) * (1 + u ^ p) ^ k := by
                rw [hrpow]
      have hpow :
          u ^ p * (1 + u ^ p) ^ (k + 1) * (1 + u ^ p) ^ k +
            (1 + u ^ p) ^ (k + 1) * (1 + u ^ p) ^ k =
            (1 + u ^ p) ^ ((k + 1) * 2) := by
        calc
          u ^ p * (1 + u ^ p) ^ (k + 1) * (1 + u ^ p) ^ k +
              (1 + u ^ p) ^ (k + 1) * (1 + u ^ p) ^ k
              = (u ^ p + 1) * ((1 + u ^ p) ^ (k + 1) * (1 + u ^ p) ^ k) := by
                  ring
          _ = (1 + u ^ p) * ((1 + u ^ p) ^ (k + 1) * (1 + u ^ p) ^ k) := by
                ring
          _ = (1 + u ^ p) ^ ((k + 1) * 2) := by
                calc
                  (1 + u ^ p) * ((1 + u ^ p) ^ (k + 1) * (1 + u ^ p) ^ k)
                      = (1 + u ^ p) ^ (k + 1) * ((1 + u ^ p) * (1 + u ^ p) ^ k) := by
                          ring
                  _ = (1 + u ^ p) ^ (k + 1) * (1 + u ^ p) ^ (k + 1) := by
                        rw [pow_succ']
                  _ = (1 + u ^ p) ^ ((k + 1) + (k + 1)) := by
                        rw [← pow_add]
                  _ = (1 + u ^ p) ^ ((k + 1) * 2) := by
                        congr 1
                        omega
      calc
        ((s * u ^ (s - 1)) * (1 + u ^ p) ^ (k + 1) -
              u ^ s * ((((k + 1 : ℕ) : ℝ)) * (1 + u ^ p) ^ k * (p * u ^ (p - 1)))) /
            ((1 + u ^ p) ^ (k + 1)) ^ 2
            =
              s * u ^ (s - 1) / (1 + u ^ p) ^ (k + 1) -
                (((k + 1 : ℕ) : ℝ) * p) * u ^ (s + p - 1) / (1 + u ^ p) ^ (k + 2) := by
                  field_simp [hu.ne', hden_pos.ne']
                  rw [hrpow']
                  ring_nf
        _ = integrandDeriv p (k + 1) s u := by
              rw [integrandDeriv_eq_split (p := p) (j := k + 1) (s := s) hu]

/-- At a positive argument `u`, the real-power kernel has derivative `integrandDeriv p j s u`. -/
lemma integrand_hasDerivAt_pos {p s u : ℝ} {j : ℕ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ ↦ x ^ s / (1 + x ^ p) ^ j)
      (integrandDeriv p j s u) u := by
  -- differentiate the quotient directly, then rewrite the exact raw
  -- denominator-squared derivative once through `integrandDeriv_eq_quotientRule`.
  have hnum :
      HasDerivAt (fun x : ℝ ↦ x ^ s) (s * u ^ (s - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have hpow :
      HasDerivAt (fun x : ℝ ↦ x ^ p) (p * u ^ (p - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have hden := (hpow.const_add 1).pow j
  have hden_ne : (1 + u ^ p) ^ j ≠ 0 := by
    refine pow_ne_zero _ ?_
    linarith [Real.rpow_nonneg hu.le p]
  have hraw := hnum.div hden hden_ne
  refine (integrandDeriv_eq_quotientRule (p := p) (j := j) (s := s) hu).symm ▸ ?_
  change HasDerivAt ((fun x : ℝ ↦ x ^ s) / (fun x ↦ 1 + x ^ p) ^ j)
    (((s * u ^ (s - 1)) * (1 + u ^ p) ^ j -
        u ^ s * ((j : ℝ) * (1 + u ^ p) ^ (j - 1) * (p * u ^ (p - 1)))) /
      ((1 + u ^ p) ^ j) ^ 2) u
  exact hraw

end KernelMoment

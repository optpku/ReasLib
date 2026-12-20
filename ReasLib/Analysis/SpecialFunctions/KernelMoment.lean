/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import ReasLib.Analysis.SpecialFunctions.KernelMoment.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Bounds and derivatives of a power-law kernel

On positive inputs the kernel is nonnegative and bounded above by `u^s`,
with a sharper bound `u^(s - jp)` for `p > 0` and `u ≥ 1`. This module also
gives the derivative at positive inputs, antitonicity for `p > 0` and `s ≤ 0`,
continuity at zero for positive `p` and `s`, and the finite quadrature's
prefix formula.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 7.
-/

public section

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace KernelMoment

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

/-- Dividing a quadrature sum by a positive mesh
factor recovers the bare range-sum of kernel integrands. -/
lemma sumRangeIntegrand_eq_quadratureSum_div
    {p s h : ℝ} {j m : ℕ} (h_h : 0 < h) :
    (∑ k ∈ Finset.range m,
        KernelMoment.integrand p j s (((k + 1 : ℕ) : ℝ) * h)) =
      KernelMoment.quadratureSum p j s m h / h := by
  -- Expand the quadrature sum once and cancel the common positive factor `h`
  -- term by term.
  rw [quadratureSum_eq_sumRangeSeries, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro k hk
  field_simp [h_h.ne']

/-- Multiplying `h^(a - 1)` by `h` recovers `h^a`
on the positive half-line. -/
private lemma rpow_sub_one_mul
    {h a : ℝ} (h_h : 0 < h) :
    h ^ (a - 1) * h = h ^ a := by
  -- Rewrite the trailing `h` as `h^1`, then merge the exponents once.
  calc
    h ^ (a - 1) * h = h ^ (a - 1) * h ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = h ^ ((a - 1) + 1) := by rw [← Real.rpow_add h_h]
    _ = h ^ a := by
          congr 1
          ring

/-- Once the scaled kernel derivative is expanded at a
positive input, the product-rule numerator collapses to the clean balance
expression used throughout the derivative formulas. -/
private lemma scaledIntegrandSummand_balance_eq
    {p s a h : ℝ} {j : ℕ} (h_a : 0 < a) (h_h : 0 < h) :
    KernelMoment.integrand p j s (a * h) +
        h * a * KernelMoment.integrandDeriv p j s (a * h) =
      ((s + 1) * KernelMoment.integrand p j s (a * h)) -
        ((j : ℝ) * p) *
          KernelMoment.integrand p (j + 1) (s + p) (a * h) := by
  have h_ah : 0 < a * h := by
    positivity
  have hsplit :=
    KernelMoment.integrandDeriv_eq_split (p := p) (j := j) (s := s) h_ah
  have hpow_s :
      (a * h) ^ (s - 1) * (h * a) = (a * h) ^ s := by
    rw [mul_comm h a, rpow_sub_one_mul (h := a * h) (a := s) h_ah]
  have hpow_sp :
      (a * h) ^ (s + p - 1) * (h * a) = (a * h) ^ (s + p) := by
    rw [mul_comm h a, rpow_sub_one_mul (h := a * h) (a := s + p) h_ah]
  have hmul_s :
      h * a * (s * (a * h) ^ (s - 1) / (1 + (a * h) ^ p) ^ j) =
        s * KernelMoment.integrand p j s (a * h) := by
    calc
      h * a * (s * (a * h) ^ (s - 1) / (1 + (a * h) ^ p) ^ j)
          = s * (((a * h) ^ (s - 1) * (h * a)) / (1 + (a * h) ^ p) ^ j) := by
              ring
      _ = s * ((a * h) ^ s / (1 + (a * h) ^ p) ^ j) := by
            rw [hpow_s]
      _ = s * KernelMoment.integrand p j s (a * h) := by
            rw [KernelMoment.integrand_def]
  have hmul_sp :
      h * a *
          (((j : ℝ) * p) * (a * h) ^ (s + p - 1) / (1 + (a * h) ^ p) ^ (j + 1)) =
        ((j : ℝ) * p) * KernelMoment.integrand p (j + 1) (s + p) (a * h) := by
    calc
      h * a *
          (((j : ℝ) * p) * (a * h) ^ (s + p - 1) / (1 + (a * h) ^ p) ^ (j + 1))
          =
        ((j : ℝ) * p) * (((a * h) ^ (s + p - 1) * (h * a)) / (1 + (a * h) ^ p) ^ (j + 1)) := by
              ring
      _ = ((j : ℝ) * p) * ((a * h) ^ (s + p) / (1 + (a * h) ^ p) ^ (j + 1)) := by
            rw [hpow_sp]
      _ = ((j : ℝ) * p) * KernelMoment.integrand p (j + 1) (s + p) (a * h) := by
            rw [KernelMoment.integrand_def]
  -- Expand the split derivative once, then rewrite the chain factor `h * a`
  -- back to the base point `a * h`.
  rw [hsplit]
  calc
    KernelMoment.integrand p j s (a * h) +
        h * a *
          (s * (a * h) ^ (s - 1) / (1 + (a * h) ^ p) ^ j -
            ((j : ℝ) * p) * (a * h) ^ (s + p - 1) / (1 + (a * h) ^ p) ^ (j + 1))
        =
      KernelMoment.integrand p j s (a * h) +
        s * KernelMoment.integrand p j s (a * h) -
          ((j : ℝ) * p) *
            KernelMoment.integrand p (j + 1) (s + p) (a * h) := by
              rw [mul_sub, hmul_s, hmul_sp]
              ring
    _ =
      ((s + 1) * KernelMoment.integrand p j s (a * h)) -
        ((j : ℝ) * p) *
          KernelMoment.integrand p (j + 1) (s + p) (a * h) := by
            ring

/-- On the positive branch, the unstable product
`u * KernelMoment.integrand ... (a * u)` can be rewritten as a constant
multiple of the shifted kernel integrand. -/
private lemma scaledIntegrandSummand_eq_inv_mul_shiftedIntegrand
    {p s a u : ℝ} {j : ℕ} (h_a : 0 < a) (h_u : 0 < u) :
    u * KernelMoment.integrand p j s (a * u) =
      (1 / a) * KernelMoment.integrand p j (s + 1) (a * u) := by
  have h_au : 0 < a * u := by
    positivity
  have hpow :
      (a * u) ^ (s + 1) = (a * u) ^ s * (a * u) := by
    calc
      (a * u) ^ (s + 1) = (a * u) ^ (s + (1 : ℝ)) := by ring_nf
      _ = (a * u) ^ s * (a * u) ^ (1 : ℝ) := by rw [Real.rpow_add h_au]
      _ = (a * u) ^ s * (a * u) := by rw [Real.rpow_one]
  -- Route correction: rewrite the product summand before differentiating so
  -- the derivative stays in the stable `KernelMoment.integrand` spelling.
  rw [KernelMoment.integrand_def, KernelMoment.integrand_def]
  calc
    u * ((a * u) ^ s / (1 + (a * u) ^ p) ^ j)
        = (u * (a * u) ^ s) / (1 + (a * u) ^ p) ^ j := by
            ring
    _ =
        ((1 / a) * (a * u) ^ (s + 1)) / (1 + (a * u) ^ p) ^ j := by
          congr 1
          calc
            u * (a * u) ^ s = (1 / a) * (a * (u * (a * u) ^ s)) := by
              field_simp [h_a.ne']
            _ = (1 / a) * ((a * u) ^ s * (a * u)) := by
                  ring
            _ = (1 / a) * (a * u) ^ (s + 1) := by
                  rw [hpow]
    _ =
        (1 / a) * ((a * u) ^ (s + 1) / (1 + (a * u) ^ p) ^ j) := by
          ring

/-- At positive dilation `a` and mesh `h`, the derivative of the dilated kernel
is `a` times the kernel derivative at `a * h`. -/
private lemma integrand_constMul_hasDerivAt
    {p s a h : ℝ} {j : ℕ} (h_a : 0 < a) (h_h : 0 < h) :
    HasDerivAt
      (fun u : ℝ ↦ KernelMoment.integrand p j s (a * u))
      (a * KernelMoment.integrandDeriv p j s (a * h))
      h := by
  have h_ah : 0 < a * h := by
    positivity
  have h_mul : HasDerivAt (fun u : ℝ ↦ a * u) a h := by
    simpa using (hasDerivAt_const_mul (x := h) a)
  -- Route correction: cross the affine precomposition boundary once so the
  -- downstream mesh-profile derivatives stay in the owner spelling.
  have h_comp :
      HasDerivAt
        (((fun x : ℝ ↦ x ^ s / (1 + x ^ p) ^ j) ∘ fun u : ℝ ↦ a * u))
        (KernelMoment.integrandDeriv p j s (a * h) * a)
        h := by
    simpa [Function.comp] using
      (KernelMoment.integrand_hasDerivAt_pos (p := p) (j := j) (s := s) (u := a * h) h_ah).comp h
        h_mul
  change HasDerivAt
      (((fun x : ℝ ↦ x ^ s / (1 + x ^ p) ^ j) ∘ fun u : ℝ ↦ a * u))
      (a * KernelMoment.integrandDeriv p j s (a * h))
      h
  simpa [mul_comm, mul_left_comm, mul_assoc] using h_comp

/-- Each scaled kernel summand has the clean
balance derivative needed by the whole-quadrature recurrence. -/
private lemma scaledIntegrandSummand_hasDerivAt_pos
    {p s a h : ℝ} {j : ℕ} (h_a : 0 < a) (h_h : 0 < h) :
    HasDerivAt
      (fun u : ℝ ↦ u * KernelMoment.integrand p j s (a * u))
      (((s + 1) * KernelMoment.integrand p j s (a * h)) -
        ((j : ℝ) * p) *
          KernelMoment.integrand p (j + 1) (s + p) (a * h))
      h := by
  have h_integrand :=
    integrand_constMul_hasDerivAt
      (p := p) (j := j) (s := s) (a := a) (h := h) h_a h_h
  have h_prod : HasDerivAt
      (fun u : ℝ ↦ u * KernelMoment.integrand p j s (a * u))
      (KernelMoment.integrand p j s (a * h) +
        h * (a * KernelMoment.integrandDeriv p j s (a * h)))
      h := by
    -- Differentiate the product in owner spelling, leaving only the raw
    -- balance identity to normalize afterwards.
    change HasDerivAt
        (id * fun u : ℝ ↦ KernelMoment.integrand p j s (a * u))
        (KernelMoment.integrand p j s (a * h) +
          h * (a * KernelMoment.integrandDeriv p j s (a * h)))
        h
    simpa [id, mul_assoc, mul_left_comm, mul_comm, add_comm, add_left_comm, add_assoc] using
      (hasDerivAt_id h).mul h_integrand
  have h_value :
      KernelMoment.integrand p j s (a * h) + h * (a * KernelMoment.integrandDeriv p j s (a * h)) =
        ((s + 1) * KernelMoment.integrand p j s (a * h)) -
          ((j : ℝ) * p) *
            KernelMoment.integrand p (j + 1) (s + p) (a * h) := by
    simpa [mul_assoc] using
      scaledIntegrandSummand_balance_eq
        (p := p) (j := j) (s := s) (a := a) (h := h) h_a h_h
  exact h_value ▸ h_prod

/-- At positive mesh width `h`, the derivative of the finite kernel quadrature is
a linear combination of the original quadrature and the one with order `j + 1`
and exponent `s + p`, divided by `h`. -/
lemma quadratureSum_hasDerivAt_pos
    {p s h : ℝ} {j m : ℕ} (h_h : 0 < h) :
    HasDerivAt
      (fun u : ℝ ↦ KernelMoment.quadratureSum p j s m u)
      ((((s + 1) * KernelMoment.quadratureSum p j s m h) -
          ((j : ℝ) * p) * KernelMoment.quadratureSum p (j + 1) (s + p) m h) / h)
      h := by
  have hsum :
      HasDerivAt
        (fun u : ℝ ↦
          ∑ k ∈ Finset.range m,
            u * KernelMoment.integrand p j s (((k + 1 : ℕ) : ℝ) * u))
        (∑ k ∈ Finset.range m,
          (((s + 1) * KernelMoment.integrand p j s (((k + 1 : ℕ) : ℝ) * h)) -
            ((j : ℝ) * p) *
              KernelMoment.integrand p (j + 1) (s + p) (((k + 1 : ℕ) : ℝ) * h)))
        h := by
    -- Differentiate the `range m` spelling termwise.
    refine HasDerivAt.fun_sum ?_
    intro k hk
    have hk_pos : 0 < (((k + 1 : ℕ) : ℝ)) := by
      positivity
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (scaledIntegrandSummand_hasDerivAt_pos
        (p := p) (j := j) (s := s) (a := ((k + 1 : ℕ) : ℝ)) hk_pos h_h)
  have h_sum_main :
      (∑ k ∈ Finset.range m,
        KernelMoment.integrand p j s (((k + 1 : ℕ) : ℝ) * h)) =
      KernelMoment.quadratureSum p j s m h / h :=
    sumRangeIntegrand_eq_quadratureSum_div
      (p := p) (j := j) (s := s) (m := m) h_h
  have h_sum_shift :
      (∑ k ∈ Finset.range m,
        KernelMoment.integrand p (j + 1) (s + p) (((k + 1 : ℕ) : ℝ) * h)) =
      KernelMoment.quadratureSum p (j + 1) (s + p) m h / h :=
    sumRangeIntegrand_eq_quadratureSum_div
      (p := p) (j := j + 1) (s := s + p) (m := m) h_h
  convert hsum using 1
  · ext u
    rw [quadratureSum_eq_sumRangeSeries]
  · symm
    calc
      ∑ k ∈ Finset.range m,
          ((s + 1) * KernelMoment.integrand p j s (((k + 1 : ℕ) : ℝ) * h) -
            ((j : ℝ) * p) *
              KernelMoment.integrand p (j + 1) (s + p) (((k + 1 : ℕ) : ℝ) * h))
          =
        (∑ k ∈ Finset.range m,
            (s + 1) * KernelMoment.integrand p j s (((k + 1 : ℕ) : ℝ) * h)) -
          ∑ k ∈ Finset.range m,
            ((j : ℝ) * p) *
              KernelMoment.integrand p (j + 1) (s + p) (((k + 1 : ℕ) : ℝ) * h) := by
              rw [Finset.sum_sub_distrib]
      _ =
        (s + 1) *
            (∑ k ∈ Finset.range m,
              KernelMoment.integrand p j s (((k + 1 : ℕ) : ℝ) * h)) -
          ((j : ℝ) * p) *
            (∑ k ∈ Finset.range m,
              KernelMoment.integrand p (j + 1) (s + p) (((k + 1 : ℕ) : ℝ) * h)) := by
                rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ =
        (s + 1) * (KernelMoment.quadratureSum p j s m h / h) -
          ((j : ℝ) * p) * (KernelMoment.quadratureSum p (j + 1) (s + p) m h / h) := by
                rw [h_sum_main, h_sum_shift]
      _ =
        (((s + 1) * KernelMoment.quadratureSum p j s m h) -
            ((j : ℝ) * p) * KernelMoment.quadratureSum p (j + 1) (s + p) m h) / h := by
              field_simp [h_h.ne']

end KernelMoment

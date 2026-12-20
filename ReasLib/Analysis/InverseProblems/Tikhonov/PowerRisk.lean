/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.Tikhonov.SeriesRisk
public import ReasLib.Analysis.SpecialFunctions.KernelMoment.Series
public import Mathlib.Topology.NhdsWithin
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tikhonov risk for power-law spectra

Scaled successor-index powers model the coefficients and eigenvalues. The
bias, variance, and risk formulas reduce the associated spectral sums to
discrete kernel series.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace TikhonovEstimation.PowerRisk

/-- The scaled power sequence with term `scale * (k + 1)^(-decay)`. -/
@[expose, reducible] def powerSequence (scale decay : ℝ) (k : ℕ) : ℝ :=
  scale * ((k : ℝ) + 1) ^ (-decay)

/-- A scaled power sequence is summable when its decay exponent exceeds one. -/
lemma summable_powerSequence {scale decay : ℝ} (hdecay : 1 < decay) :
    Summable (powerSequence scale decay) := by
  exact ((Real.summable_nat_rpow.2 (by linarith : -decay < -1)).comp_injective
    Nat.succ_injective |>.congr (fun k ↦ by simp [Nat.cast_add, Nat.cast_one])).mul_left scale

/-- With positive scale and decay, each term of a scaled power sequence is at
most its scale. -/
lemma powerSequence_le {scale decay : ℝ} (hscale : 0 < scale) (hdecay : 0 < decay) (k : ℕ) :
    powerSequence scale decay k ≤ scale := by
  dsimp [powerSequence]
  have ht : ((k : ℝ) + 1) ^ (-decay) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
  nlinarith

/-- For positive `c` and `p`, the mesh `(α n / c)^(1/p)` tends to zero from
above when the eventually positive parameter sequence `α` tends to zero. -/
lemma rescaledStep_tendsto {α : ℕ → ℝ} {c p : ℝ} (hc : 0 < c) (hp : 0 < p)
    (hα : Tendsto α atTop (𝓝 0)) (hαpos : ∀ᶠ n in atTop, 0 < α n) :
    Tendsto (fun n ↦ (α n / c) ^ (1 / p)) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.2
  constructor
  · have hdiv : Tendsto (fun n ↦ α n / c) atTop (𝓝 0) := by simpa using hα.div_const c
    have ht := hdiv.rpow_const (p := 1 / p) (Or.inr (one_div_pos.2 hp).le)
    simpa only [Real.zero_rpow (ne_of_gt (one_div_pos.2 hp))] using ht
  · exact hαpos.mono fun n hn ↦ Real.rpow_pos_of_pos (div_pos hn hc) _

/-- For positive spectral scale `c`, the cubic bias moment of power-law
sequences is `b / c²` times the order-three kernel series at exponent `2 * p - q`
and parameter `x / c`. -/
lemma biasMoment_eq {b c p q x : ℝ} (hc : 0 < c) :
    SeriesRisk.biasMoment (powerSequence b q) (powerSequence c p) x =
      (b / c ^ 2) * KernelMoment.series p 3 (2 * p - q) (x / c) := by
  unfold SeriesRisk.biasMoment KernelMoment.series
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  have hi : 0 < (k : ℝ) + 1 := by positivity
  have hz : ((k : ℝ) + 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos hi _).ne'
  have hpw : ((k : ℝ) + 1) ^ (2 * p - q) =
      ((k : ℝ) + 1) ^ (-q) * (((k : ℝ) + 1) ^ p) ^ 2 := by
    rw [← Real.rpow_mul_natCast hi.le, ← Real.rpow_add hi]
    congr 1
    ring
  dsimp [powerSequence]
  have hden : c / ((k : ℝ) + 1) ^ p + x =
      (c / ((k : ℝ) + 1) ^ p) * (1 + x / c * ((k : ℝ) + 1) ^ p) := by
    field_simp [hc.ne', hz] <;> ring
  rw [Real.rpow_neg hi.le p, hpw, ← div_eq_mul_inv, hden, mul_pow]
  by_cases hzero : 1 + x / c * ((k : ℝ) + 1) ^ p = 0
  · simp [hzero]
  · field_simp [hc.ne', hz, hzero] <;> ring

/-- For positive spectral scale `c` and order `j` equal to two or three,
the variance moment is `c / c^j` times the kernel series at exponent
`(j - 1) * p` and parameter `x / c`. -/
lemma varianceMoment_eq {c p x : ℝ} (hc : 0 < c) (j : ℕ) (hj : j = 2 ∨ j = 3) :
    SeriesRisk.varianceMoment (powerSequence c p) j x =
      (c / c ^ j) * KernelMoment.series p j (((j : ℝ) - 1) * p) (x / c) := by
  unfold SeriesRisk.varianceMoment KernelMoment.series
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  have hi : 0 < (k : ℝ) + 1 := by positivity
  have hz : ((k : ℝ) + 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos hi _).ne'
  have hpw : ((k : ℝ) + 1) ^ (((j : ℝ) - 1) * p) =
      (((k : ℝ) + 1) ^ p) ^ j / ((k : ℝ) + 1) ^ p := by
    rw [sub_mul, one_mul, Real.rpow_sub hi, mul_comm (j : ℝ) p,
      Real.rpow_mul hi.le, Real.rpow_natCast]
  dsimp [powerSequence]
  have hden : c / ((k : ℝ) + 1) ^ p + x =
      (c / ((k : ℝ) + 1) ^ p) * (1 + x / c * ((k : ℝ) + 1) ^ p) := by
    field_simp [hc.ne', hz] <;> ring
  rw [Real.rpow_neg hi.le p, hpw, ← div_eq_mul_inv, hden, mul_pow]
  by_cases hzero : 1 + x / c * ((k : ℝ) + 1) ^ p = 0
  · rcases hj with rfl | rfl <;> simp [hzero]
  · rcases hj with rfl | rfl <;> field_simp [hc.ne', hz, hzero] <;> ring

/-- With positive scales, decay exponents exceeding one, and a positive
regularization parameter `x`, the spectral risk splits into the quadratic
kernel-series bias and the order-two variance scaled by the noise level `δ`. -/
lemma risk_eq {b c p q δ x : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hp : 1 < p) (hq : 1 < q) (hx : 0 < x) :
    SeriesRisk.risk (powerSequence b q) (powerSequence c p) δ x =
      x ^ 2 * (b / c ^ 2) * KernelMoment.series p 2 (2 * p - q) (x / c) +
        δ * SeriesRisk.varianceMoment (powerSequence c p) 2 x := by
  have ha : ∀ k, 0 ≤ powerSequence b q k := by
    intro k
    dsimp [powerSequence]
    positivity
  have hd : ∀ k, 0 ≤ powerSequence c p k := by
    intro k
    dsimp [powerSequence]
    positivity
  have hsa := summable_powerSequence (scale := b) hq
  have hsd := summable_powerSequence (scale := c) hp
  have hbeq : (∑' k, powerSequence b q k / (powerSequence c p k + x) ^ 2) =
      (b / c ^ 2) * KernelMoment.series p 2 (2 * p - q) (x / c) := by
    unfold KernelMoment.series
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    have hi : 0 < (k : ℝ) + 1 := by positivity
    have hz : ((k : ℝ) + 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos hi _).ne'
    have hpw : ((k : ℝ) + 1) ^ (2 * p - q) =
        ((k : ℝ) + 1) ^ (-q) * (((k : ℝ) + 1) ^ p) ^ 2 := by
      rw [← Real.rpow_mul_natCast hi.le, ← Real.rpow_add hi]
      congr 1
      ring
    dsimp [powerSequence]
    have hden : c / ((k : ℝ) + 1) ^ p + x =
        (c / ((k : ℝ) + 1) ^ p) * (1 + x / c * ((k : ℝ) + 1) ^ p) := by
      field_simp [hc.ne', hz] <;> ring
    rw [Real.rpow_neg hi.le p, hpw, ← div_eq_mul_inv, hden, mul_pow]
    have hnonzero : 1 + x / c * ((k : ℝ) + 1) ^ p ≠ 0 := by positivity
    field_simp [hc.ne', hz, hnonzero] <;> ring
  rw [SeriesRisk.risk_eq_split ha hd hsa hsd hx, hbeq, mul_assoc]

end TikhonovEstimation.PowerRisk

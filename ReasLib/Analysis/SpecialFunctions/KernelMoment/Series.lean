/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.SpecialFunctions.KernelMoment.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete power-law kernel series

The successor-index kernel series has an independent real denominator parameter.
It rescales the uniform-grid quadrature at positive mesh sizes and has a
dominated limit at zero when the numerator powers are summable.
-/

public section

noncomputable section

open Filter
open scoped Topology

/-- For positive `c` and `p`, the mesh `(α n / c)^(1/p)` tends to zero from
above when the eventually positive parameter sequence `α` tends to zero. -/
lemma TikhonovEstimation.PowerRisk.rescaledStep_tendsto
    {α : ℕ → ℝ} {c p : ℝ} (hc : 0 < c) (hp : 0 < p)
    (hα : Tendsto α atTop (𝓝 0)) (hαpos : ∀ᶠ n in atTop, 0 < α n) :
    Tendsto (fun n ↦ (α n / c) ^ (1 / p)) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.2
  constructor
  · have hdiv : Tendsto (fun n ↦ α n / c) atTop (𝓝 0) := by simpa using hα.div_const c
    have ht := hdiv.rpow_const (p := 1 / p) (Or.inr (one_div_pos.2 hp).le)
    simpa only [Real.zero_rpow (ne_of_gt (one_div_pos.2 hp))] using ht
  · exact hαpos.mono fun n hn ↦ Real.rpow_pos_of_pos (div_pos hn hc) _

namespace KernelMoment

/-- The totalized successor-index sum with numerator exponent `s`, denominator
`(1 + ρ * (k + 1)^p)^j`, and real parameter `ρ`. -/
@[expose, reducible] def series (p : ℝ) (j : ℕ) (s ρ : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 1) ^ s / (1 + ρ * ((k : ℝ) + 1) ^ p) ^ j

/-- At a positive mesh size `h`, the series at parameter `h^p` equals the
infinite-grid quadrature multiplied by `h^(-s-1)`. -/
lemma series_eq_quadrature {p s h : ℝ} {j : ℕ} (hh : 0 < h) :
    series p j s (h ^ p) = h ^ (-s - 1) * KernelMoment.quadratureSeries p j s h := by
  unfold series KernelMoment.quadratureSeries
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hr : h ^ (-s - 1) * (h * h ^ s) = 1 := by
    calc
      _ = h ^ (-s - 1) * (h ^ (1 : ℝ) * h ^ s) := by rw [Real.rpow_one]
      _ = h ^ ((-s - 1) + (1 + s)) := by rw [Real.rpow_add hh, Real.rpow_add hh]
      _ = 1 := by rw [show (-s - 1) + (1 + s) = 0 by ring, Real.rpow_zero]
  simp only [KernelMoment.integrand_def, Nat.cast_add, Nat.cast_one]
  rw [Real.mul_rpow hk.le hh.le, Real.mul_rpow hk.le hh.le]
  rw [show h ^ p * ((k : ℝ) + 1) ^ p = ((k : ℝ) + 1) ^ p * h ^ p by ring]
  symm
  calc
    _ = (h ^ (-s - 1) * (h * h ^ s)) *
        (((k : ℝ) + 1) ^ s / (1 + ((k : ℝ) + 1) ^ p * h ^ p) ^ j) := by ring
    _ = _ := by rw [hr, one_mul]

/-- For `s < -1`, the kernel series tends to the sum of its numerator powers
along every eventually nonnegative sequence of parameters tending to zero. -/
lemma series_tendsto_at_zero {α : ℕ → ℝ} {p s : ℝ} {j : ℕ}
    (hs : s < -1) (hα : Tendsto α atTop (𝓝 0))
    (hαpos : ∀ᶠ n in atTop, 0 ≤ α n) :
    Tendsto (fun n ↦ series p j s (α n)) atTop
      (𝓝 (∑' k : ℕ, ((k : ℝ) + 1) ^ s)) := by
  have hsum : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ s) := by
    simpa only [Function.comp_def, Nat.cast_succ] using
      (Real.summable_nat_rpow.2 hs).comp_injective Nat.succ_injective
  unfold series
  apply tendsto_tsum_of_dominated_convergence hsum
  · intro k
    have ht := (tendsto_const_nhds (x := ((k : ℝ) + 1) ^ s) (f := atTop)).div (((hα.mul_const (((k : ℝ) + 1) ^ p)).const_add 1).pow j)
      (by simp)
    simpa using! ht
  · filter_upwards [hαpos] with n hn k
    have hk : 0 < (k : ℝ) + 1 := by positivity
    have hden : 1 ≤ 1 + α n * ((k : ℝ) + 1) ^ p := by
      linarith [mul_nonneg hn (Real.rpow_nonneg hk.le p)]
    have hpow : 1 ≤ (1 + α n * ((k : ℝ) + 1) ^ p) ^ j := one_le_pow₀ hden
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_self (Real.rpow_nonneg hk.le s) hpow

end KernelMoment

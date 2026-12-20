/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, ReasBook Team, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import ReasLib.Analysis.InverseProblems.SpectralFilter.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Scalar filters for spectral regularization

The truncated singular value decomposition (TSVD) filter keeps a component
when its squared singular value meets the cutoff. The Tikhonov filter
assigns a weight equal to the squared singular value divided by its sum with
the regularization parameter. At a fixed positive singular value both
weights approach one as the parameter decreases to zero, and their filtered
inverse coefficients are bounded by the reciprocal square root of the
positive parameter. The module also provides squared TSVD bias and inverse
bounds and the discrete filters with a size-dependent parameter rescaling.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 1, 2, and 7.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace SpectralFilter

/-- The TSVD scalar weight is one at or above the regularization threshold. -/
theorem tsvd_eq_one_of_le {α lam : ℝ} (h : α ≤ lam) : tsvd α lam = 1 :=
  ite_eq_left h

/-- The TSVD scalar weight is zero strictly below the regularization threshold. -/
theorem tsvd_eq_zero_of_lt {α lam : ℝ} (h : lam < α) : tsvd α lam = 0 :=
  ite_eq_right (not_le_of_gt h)

/-- The Tikhonov scalar weight is the spectral value divided by the sum of the
regularization parameter and the spectral value. -/
theorem tikhonov_apply (α lam : ℝ) : tikhonov α lam = lam / (α + lam) :=
  rfl

/-- For positive `α` and `s`, the square bound `α ≤ s ^ 2` gives the
reciprocal bound `1 / s ≤ 1 / Real.sqrt α`. -/
private lemma one_div_le_one_div_sqrt_of_le_sq
    {α s : ℝ} (hα : 0 < α) (hs : 0 < s) (hαs : α ≤ s ^ 2) :
    1 / s ≤ 1 / Real.sqrt α := by
  have hsqrt_le : Real.sqrt α ≤ s := (Real.sqrt_le_left (le_of_lt hs)).2 hαs
  exact one_div_le_one_div_of_le (Real.sqrt_pos_of_pos hα) hsqrt_le

/-- Evaluating the Tikhonov filter at `s ^ 2` and dividing by nonzero `s`
gives the ratio `s / (α + s ^ 2)`. -/
lemma tikhonovAtSquare_div_eq_ratio
    {α s : ℝ} (hs : s ≠ 0) :
    tikhonov α (s ^ 2) / s = s / (α + s ^ 2) := by
  rw [tikhonov_apply, div_div, pow_two]
  exact mul_div_mul_right s (α + s * s) hs

/-- For any real regularization parameter `α` and coefficient `s`, the Tikhonov
filter at `s ^ 2` divided by `s` equals `s / (s ^ 2 + α)`, including at `s = 0`. -/
theorem tikhonov_sq_div_eq_ratio (α s : ℝ) :
    tikhonov α (s ^ 2) / s = s / (s ^ 2 + α) := by
  by_cases hs : s = 0
  · simp [hs]
  · simpa only [add_comm α (s ^ 2)] using tikhonovAtSquare_div_eq_ratio (α := α) hs

/-- For positive `α` and `s`, the normalized Tikhonov ratio
`s / (α + s ^ 2)` is at most `1 / Real.sqrt α`. -/
private lemma tikhonovRatio_le_one_div_sqrt
    {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    s / (α + s ^ 2) ≤ 1 / Real.sqrt α := by
  have hsqrt : 0 < Real.sqrt α := Real.sqrt_pos_of_pos hα
  have hden : 0 < α + s ^ 2 := by
    positivity
  have hquad : s * Real.sqrt α ≤ α + s ^ 2 := by
    have hprod : 0 ≤ s * Real.sqrt α := mul_nonneg hs.le hsqrt.le
    nlinarith [sq_nonneg (s - Real.sqrt α), Real.sq_sqrt hα.le]
  have hstep : s ≤ (α + s ^ 2) / Real.sqrt α :=
    (le_div_iff₀ hsqrt).2 hquad
  exact (div_le_iff₀ hden).2 (by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hstep)

/-- For positive `α` and `s`, the TSVD inverse factor `tsvd α (s ^ 2) / s`
is at most `1 / Real.sqrt α`. -/
theorem tsvdInverseBound
    {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    tsvd α (s ^ 2) / s ≤ 1 / Real.sqrt α := by
  by_cases hcut : α ≤ s ^ 2
  · rw [tsvd_eq_one_of_le hcut]
    exact one_div_le_one_div_sqrt_of_le_sq hα hs hcut
  · rw [tsvd_eq_zero_of_lt (lt_of_not_ge hcut), zero_div]
    positivity

/-- For positive cutoff `α` and singular value `σ`, the squared TSVD bias coefficient
weighted by `σ ^ 2` is at most `α`. -/
theorem tsvd_bias_coeff_sq_le
    {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    (tsvd α (σ ^ 2) - 1) ^ 2 * σ ^ 2 ≤ α := by
  by_cases hcut : α ≤ σ ^ 2
  · simpa [tsvd_eq_one_of_le hcut] using hα.le
  · have hlt : σ ^ 2 < α := lt_of_not_ge hcut
    simpa [tsvd_eq_zero_of_lt hlt] using hlt.le

/-- For positive cutoff `α` and singular value `s`, the squared Gramian-weighted TSVD
residual `((1 - tsvd α (s ^ 2)) * s ^ 2) ^ 2` is at most `α ^ 2`. -/
theorem tsvd_residual_sq_le
    {α s : ℝ} (hα_pos : 0 < α) (_hs_pos : 0 < s) :
    (((1 - SpectralFilter.tsvd α (s ^ 2)) * s ^ 2) ^ 2) ≤ α ^ 2 := by
  by_cases hcut : α ≤ s ^ 2
  · -- In the retained branch the TSVD residual coefficient vanishes.
    simpa [SpectralFilter.tsvd_eq_one_of_le hcut] using (sq_nonneg α)
  · -- In the truncated branch the residual is exactly `s ^ 2`, which is `< α`.
    have hsq_lt : s ^ 2 < α := lt_of_not_ge hcut
    simpa [SpectralFilter.tsvd_eq_zero_of_lt hsq_lt] using
      (sq_le_sq₀ (sq_nonneg s) hα_pos.le).2 hsq_lt.le

/-- For positive cutoff `α` and singular value `σ`, the squared TSVD inverse
coefficient is at most `1 / α`. -/
theorem tsvd_inverse_coeff_sq_le
    {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    (tsvd α (σ ^ 2) / σ) ^ 2 ≤ 1 / α := by
  have hnonneg : 0 ≤ tsvd α (σ ^ 2) / σ := by
    by_cases hcut : α ≤ σ ^ 2
    · rw [tsvd_eq_one_of_le hcut]
      positivity
    · rw [tsvd_eq_zero_of_lt (lt_of_not_ge hcut), zero_div]
  calc
    (tsvd α (σ ^ 2) / σ) ^ 2 ≤ (1 / Real.sqrt α) ^ 2 :=
      (sq_le_sq₀ hnonneg (by positivity)).2 (tsvdInverseBound hα hσ)
    _ = 1 / α := by rw [one_div_pow, Real.sq_sqrt hα.le]

/-- For positive `α` and `s`, the Tikhonov inverse factor
`tikhonov α (s ^ 2) / s` is at most `1 / Real.sqrt α`. -/
theorem tikhonovInverseBound
    {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    tikhonov α (s ^ 2) / s ≤ 1 / Real.sqrt α := by
  rw [tikhonovAtSquare_div_eq_ratio hs.ne']
  exact tikhonovRatio_le_one_div_sqrt hα hs

/-- If `w` is the TSVD or Tikhonov spectral filter, its inverse factor
`w α (s ^ 2) / s` is at most `1 / Real.sqrt α` for positive `α` and `s`. -/
theorem inverseBound_of_eq_tsvd_or_tikhonov
    {w : ℝ → ℝ → ℝ} {α s : ℝ}
    (h_filter : w = tsvd ∨ w = tikhonov) (hα : 0 < α) (hs : 0 < s) :
    w α (s ^ 2) / s ≤ 1 / Real.sqrt α := by
  rcases h_filter with rfl | rfl
  · exact tsvdInverseBound hα hs
  · exact tikhonovInverseBound hα hs

/-- For the TSVD or Tikhonov filter and a positive singular value `σ`, the scalar
bias `w α (σ ^ 2) - 1` tends to zero as `α` tends to zero from above. -/
theorem tendsto_sub_one_of_eq_tsvd_or_tikhonov
    {w : ℝ → ℝ → ℝ} {σ : ℝ}
    (hσ : 0 < σ)
    (h_filter : w = SpectralFilter.tsvd ∨ w = SpectralFilter.tikhonov) :
    Tendsto
      (fun α : ℝ ↦ w α (σ ^ 2) - 1)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 0) := by
  have hσsq : 0 < σ ^ 2 := by positivity
  rcases h_filter with rfl | rfl
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hσsq)] with α hlt
    rw [tsvd_eq_one_of_le (le_of_lt (show α < σ ^ 2 from hlt)), sub_self]
  · have hden : (0 : ℝ) + σ ^ 2 ≠ 0 := by simpa using hσsq.ne'
    have hcont :
        ContinuousAt (fun α : ℝ ↦ σ ^ 2 / (α + σ ^ 2) - 1) 0 :=
      (continuousAt_const.div (continuousAt_id.add continuousAt_const) hden).sub
        continuousAt_const
    simpa only [tikhonov_apply, zero_add, div_self hσsq.ne', sub_self] using
      hcont.continuousWithinAt.tendsto (s := Set.Ioi 0)

/-- For the TSVD or Tikhonov filter `w` and a positive singular value `s`,
the scalar weight `w α (s ^ 2)` tends to one as `α` tends to zero from above. -/
theorem tendsto_of_eq_tsvd_or_tikhonov
    {w : ℝ → ℝ → ℝ} {s : ℝ}
    (h_filter : w = SpectralFilter.tsvd ∨ w = SpectralFilter.tikhonov)
    (hs : 0 < s) :
    Tendsto
      (fun α : ℝ ↦ w α (s ^ 2))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 (1 : ℝ)) := by
  have h :=
    (SpectralFilter.tendsto_sub_one_of_eq_tsvd_or_tikhonov hs h_filter).add
      (show Tendsto (fun _ : ℝ ↦ (1 : ℝ))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (𝓝 (1 : ℝ)) from tendsto_const_nhds)
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h

/-- The discrete TSVD scalar filter rescales the regularization parameter `α` by `n`. -/
@[expose]
def discreteTsvd (n : ℕ) (α lam : ℝ) : ℝ :=
  tsvd ((n : ℝ) * α) lam

/-- The discrete TSVD weight equals the base TSVD weight at regularization parameter `(n : ℝ) * α`. -/
theorem discreteTsvd_eq_tsvd (n : ℕ) (α lam : ℝ) :
    discreteTsvd n α lam = tsvd ((n : ℝ) * α) lam := by
  unfold discreteTsvd
  rfl

/-- The discrete TSVD weight is one when `lam` is at least `(n : ℝ) * α` and zero otherwise. -/
theorem discreteTsvd_eq (n : ℕ) (α lam : ℝ) :
    discreteTsvd n α lam = if ((n : ℝ) * α) ≤ lam then 1 else 0 := by
  unfold discreteTsvd tsvd
  rfl

/-- The discrete Tikhonov scalar filter rescales the regularization parameter `α` by `n`. -/
@[expose]
def discreteTikhonov (n : ℕ) (α lam : ℝ) : ℝ :=
  tikhonov ((n : ℝ) * α) lam

/-- The discrete Tikhonov weight equals the base Tikhonov weight at regularization
parameter `(n : ℝ) * α`. -/
theorem discreteTikhonov_eq_tikhonov (n : ℕ) (α lam : ℝ) :
    discreteTikhonov n α lam = tikhonov ((n : ℝ) * α) lam := by
  unfold discreteTikhonov
  rfl

/-- The discrete Tikhonov weight is `lam` divided by the sum of `lam` and `(n : ℝ) * α`. -/
theorem discreteTikhonov_eq (n : ℕ) (α lam : ℝ) :
    discreteTikhonov n α lam = lam / (lam + (n : ℝ) * α) := by
  unfold discreteTikhonov tikhonov
  rw [add_comm]

end SpectralFilter

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.SpecialFunctions.KernelMoment.Series
public import ReasLib.Analysis.SpecialFunctions.KernelQuadrature
import ReasLib.Analysis.SpecialFunctions.Logarithm
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Small-parameter asymptotics of power-law kernel series

Rescaling the discrete series to a uniform-grid quadrature gives a power
normalization in the integrable regime and a logarithmic limit at exponent `-1`.
-/

public section

open Filter Asymptotics
open scoped Topology

namespace KernelMoment

private lemma rescaledMesh_tendsto {α : ℕ → ℝ} {c p : ℝ} (hc : 0 < c) (hp : 0 < p)
    (hα : Tendsto α atTop (𝓝 0)) (hαpos : ∀ᶠ n in atTop, 0 < α n) :
    Tendsto (fun n ↦ (α n / c) ^ (1 / p)) atTop (𝓝[>] 0) := by
  have hdiv : Tendsto (fun n ↦ α n / c) atTop (𝓝 0) := by
    simpa using hα.div_const c
  exact tendsto_nhdsWithin_iff.2
    ⟨hdiv.rpow_const_nhds_zero (one_div_pos.2 hp),
      hαpos.mono fun n hn ↦ Real.rpow_pos_of_pos (div_pos hn hc) _⟩

/-- For positive scale `c`, exponent `p`, and parameter `x`, the series at
`x / c` is the quadrature at mesh `(x / c) ^ (1 / p)` multiplied by
`c ^ ((s + 1) / p) * x ^ (-((s + 1) / p))`. -/
lemma series_eq_quadrature_rescaled {p s c x : ℝ} {j : ℕ} (hc : 0 < c) (hp : 0 < p) (hx : 0 < x) :
    series p j s (x / c) =
      c ^ ((s + 1) / p) * x ^ (-((s + 1) / p)) *
        KernelMoment.quadratureSeries p j s ((x / c) ^ (1 / p)) := by
  have hxc := div_pos hx hc
  have hh : 0 < (x / c) ^ (1 / p) := Real.rpow_pos_of_pos hxc _
  have hpow : ((x / c) ^ (1 / p)) ^ p = x / c := by
    simpa only [one_div] using Real.rpow_inv_rpow hxc.le hp.ne'
  rw [← hpow, series_eq_quadrature hh]
  rw [hpow]
  congr 1
  rw [← Real.rpow_mul hxc.le,
    show (1 / p) * (-s - 1) = -((s + 1) / p) by ring,
    Real.div_rpow hx.le hc.le, Real.rpow_neg hc.le ((s + 1) / p), div_inv_eq_mul]
  ring

/-- For positive `c` and `p` and integrability bounds `-1 < s` and
`s + 1 < j * p`, the series at `α n / c` multiplied by `(α n) ^ ((s + 1) / p)`
tends to `c ^ ((s + 1) / p)` times the kernel integral as the eventually
positive sequence `α` tends to zero. -/
lemma normalized_series_tendsto {α : ℕ → ℝ} {p s c : ℝ} {j : ℕ}
    (hc : 0 < c) (hp : 0 < p) (hs : -1 < s)
    (hd : 0 < (j : ℝ) * p - s - 1)
    (hα : Tendsto α atTop (𝓝 0)) (hαpos : ∀ᶠ n in atTop, 0 < α n) :
    Tendsto (fun n ↦ (α n) ^ ((s + 1) / p) * series p j s (α n / c)) atTop
      (𝓝 (c ^ ((s + 1) / p) * KernelMoment.integral p j s)) := by
  have ht := (quadrature_tendsto hs hd (rescaledMesh_tendsto hc hp hα hαpos)).const_mul
    (c ^ ((s + 1) / p))
  apply ht.congr'
  filter_upwards [hαpos] with n hn
  rw [series_eq_quadrature_rescaled hc hp hn]
  have hcancel : α n ^ ((s + 1) / p) * α n ^ (-((s + 1) / p)) = 1 := by
    rw [← Real.rpow_add hn, add_neg_cancel, Real.rpow_zero]
  symm
  calc
    _ = (α n ^ ((s + 1) / p) * α n ^ (-((s + 1) / p))) *
        (c ^ ((s + 1) / p) * KernelMoment.quadratureSeries p j s ((α n / c) ^ (1 / p))) := by ring
    _ = _ := by rw [hcancel, one_mul]

/-- For positive `c`, `p`, and `j * p`, the series with numerator exponent
`-1` at `α n / c`, divided by `-log (α n)`, tends to `1 / p` as the
eventually positive sequence `α` tends to zero. -/
lemma critical_series_tendsto {α : ℕ → ℝ} {c p : ℝ} {j : ℕ}
    (hc : 0 < c) (hp : 0 < p) (hj : 0 < (j : ℝ) * p)
    (hα : Tendsto α atTop (𝓝 0)) (hαpos : ∀ᶠ n in atTop, 0 < α n) :
    Tendsto (fun n ↦ series p j (-1) (α n / c) / (-Real.log (α n)))
      atTop (𝓝 (1 / p)) := by
  let h : ℕ → ℝ := fun n ↦ (α n / c) ^ (1 / p)
  let l : Filter (ℕ × ℝ) := map (fun n ↦ (0, h n)) atTop
  have hh : Tendsto Prod.snd l (𝓝[>] 0) := by
    simpa [l, h, Filter.tendsto_map'_iff, Function.comp_def] using! rescaledMesh_tendsto hc hp hα hαpos
  have hb := (KernelMoment.quadratureSeriesLogGap_isBigO hj hh).comp_tendsto
    (tendsto_map : Tendsto (fun n ↦ (0, h n)) atTop l)
  have hlog := Real.tendsto_neg_log_of_pos hα hαpos
  have ho : (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] (fun n ↦ -Real.log (α n)) := by
    exact isLittleO_one_left_iff ℝ |>.2 (tendsto_norm_atTop_atTop.comp hlog)
  have hrem : Tendsto (fun n ↦ (KernelMoment.quadratureSeries p j (-1) (h n) +
      Real.log (h n)) / (-Real.log (α n))) atTop (𝓝 0) := by
    exact (hb.trans_isLittleO ho).tendsto_div_nhds_zero
  have hinv : Tendsto (fun n ↦ (1 : ℝ) / (-Real.log (α n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using! (tendsto_inv_atTop_zero.comp hlog)
  have ht := hrem.add ((hinv.const_mul ((1 / p) * Real.log c)).add_const (1 / p))
  simp only [mul_zero, zero_add] at ht
  apply ht.congr'
  filter_upwards [hαpos, hlog.eventually (eventually_gt_atTop 0)] with n hn hln
  have hm : series p j (-1) (α n / c) = KernelMoment.quadratureSeries p j (-1) (h n) := by
    rw [series_eq_quadrature_rescaled hc hp hn]
    simp only [neg_add_cancel, zero_div, neg_zero, Real.rpow_zero, one_mul]
    rfl
  have hl : Real.log (h n) = (1 / p) * (Real.log (α n) - Real.log c) := by
    dsimp [h]
    rw [Real.log_rpow (div_pos hn hc), Real.log_div hn.ne' hc.ne']
  rw [hm, hl]
  field_simp [hp.ne', ne_of_lt (neg_pos.1 hln)]
  ring

end KernelMoment

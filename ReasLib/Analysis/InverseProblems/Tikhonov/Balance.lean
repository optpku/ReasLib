/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Asymptotics.PowerLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ReasLib.Analysis.SpecialFunctions.Logarithm

/-!
# Rates from scalar Tikhonov balance equations

Power and logarithmic bias limits determine the balanced parameter rate.
The same balance gives a normalized limit for the two-term risk.
-/

public section

open Filter Asymptotics
open scoped Topology

namespace TikhonovEstimation

/-- An eventual balance `α * B = δ * V` and positive power-normalized limits
`D` for `B` and `C` for `V` give the parameter equivalent
`(C / D) ^ (1 / (1 + v - u)) * δ ^ (1 / (1 + v - u))`
when `1 + v - u` is nonzero. -/
lemma rate_of_balance {ι : Type*} {l : Filter ι} {α δ B V : ι → ℝ} {u v C D : ℝ}
    (ha : 1 + v - u ≠ 0) (hC : 0 < C) (hD : 0 < D)
    (hδ : ∀ n, 0 ≤ δ n) (hδpos : ∀ᶠ n in l, 0 < δ n)
    (hα : ∀ᶠ n in l, 0 < α n)
    (hB : Tendsto (fun n ↦ (α n) ^ u * B n) l (𝓝 D))
    (hV : Tendsto (fun n ↦ (α n) ^ v * V n) l (𝓝 C))
    (hbalance : ∀ᶠ n in l, α n * B n = δ n * V n) :
    α ~[l] (fun n ↦ (C / D) ^ (1 / (1 + v - u)) *
      (δ n) ^ (1 / (1 + v - u))) := by
  apply Asymptotics.IsEquivalent.of_rpow_const_mul ha (div_pos hC hD) hδ hα
  apply Asymptotics.isEquivalent_const_mul_of_div_tendsto (div_pos hC hD).ne'
  have ht := hV.div hB hD.ne'
  apply ht.congr'
  filter_upwards [hα, hδpos, hbalance,
    hB.eventually (lt_mem_nhds hD)] with n hn hdn hbn hBpos
  have hBp : B n ≠ 0 := by
    intro hz
    simp [hz] at hBpos
  have hpw : α n ^ (1 + v - u) * α n ^ u = α n ^ v * α n := by
    rw [← Real.rpow_add hn, show 1 + v - u + u = v + 1 by ring,
      Real.rpow_add hn, Real.rpow_one]
  apply (div_eq_div_iff (mul_ne_zero (Real.rpow_pos_of_pos hn u).ne' hBp) hdn.ne').2
  calc
    _ = α n ^ v * (δ n * V n) := by ring
    _ = α n ^ v * (α n * B n) := by rw [hbn]
    _ = _ := by rw [← mul_assoc, ← hpw]; ring

/-- With a positive logarithm-normalized bias limit `D` and a positive
power-normalized variance limit `C`, the balanced parameter is asymptotically
equivalent to an eventually positive family tending to zero whose profile of
exponent `1 + v > 0` is eventually `(C / D) * δ`. -/
lemma critical_rate_of_balance {ι : Type*} {l : Filter ι} {α β δ B V : ι → ℝ} {v C D : ℝ}
    (ha : 0 < 1 + v) (hC : 0 < C) (hD : 0 < D)
    (hδpos : ∀ᶠ n in l, 0 < δ n)
    (hα : Tendsto α l (𝓝 0)) (hαpos : ∀ᶠ n in l, 0 < α n)
    (hβ : Tendsto β l (𝓝 0)) (hβpos : ∀ᶠ n in l, 0 < β n)
    (hB : Tendsto (fun n ↦ B n / (-Real.log (α n))) l (𝓝 D))
    (hV : Tendsto (fun n ↦ (α n) ^ v * V n) l (𝓝 C))
    (hbalance : ∀ᶠ n in l, α n * B n = δ n * V n)
    (hroot : ∀ᶠ n in l, Real.logPower (1 + v) (β n) = (C / D) * δ n) :
    α ~[l] β := by
  apply Asymptotics.IsEquivalent.of_logPower ha hα hαpos hβ hβpos
  have ht := hV.div hB hD.ne'
  have hlog := Real.tendsto_neg_log_of_pos hα hαpos
  have hlim : Tendsto (fun n ↦ Real.logPower (1 + v) (α n) / δ n) l (𝓝 (C / D)) := by
    apply ht.congr'
    filter_upwards [hαpos, hδpos, hbalance, hB.eventually (lt_mem_nhds hD),
      hlog.eventually (eventually_gt_atTop 0)] with n hn hdn hbn hBpos hln
    have hBn : B n ≠ 0 := by intro hz; simp [hz] at hBpos
    have hpw : α n ^ (1 + v) = α n ^ v * α n := by
      rw [show 1 + v = v + 1 by ring, Real.rpow_add hn, Real.rpow_one]
    change (α n ^ v * V n) / (B n / (-Real.log (α n))) = Real.logPower (1 + v) (α n) / δ n
    rw [Real.logPower, hpw]
    field_simp [hBn, hdn.ne', ne_of_lt (neg_pos.1 hln)]
    nlinarith [congrArg (fun t : ℝ ↦ (α n ^ v * Real.log (α n)) * t) hbn]
  have heq := Asymptotics.isEquivalent_const_mul_of_div_tendsto (div_pos hC hD).ne' hlim
  exact heq.congr_right (hroot.mono fun n hn ↦ hn.symm)

/-- Under the eventual balance `α * B₃ = δ * V₃`, the risk
`α ^ 2 * B₂ + δ * V₂` divided by `δ * α ^ (-r)` tends to
`C₂ + C₃ * T`, where `C₂` and `C₃` are the variance limits after power
normalization and `T` is the bias ratio limit. -/
lemma risk_normalized_tendsto {ι : Type*} {l : Filter ι} {α δ B₂ B₃ V₂ V₃ : ι → ℝ} {r C₂ C₃ T : ℝ}
    (hα : ∀ᶠ n in l, 0 < α n) (hδ : ∀ᶠ n in l, 0 < δ n)
    (hB₃ : ∀ᶠ n in l, B₃ n ≠ 0)
    (hbalance : ∀ᶠ n in l, α n * B₃ n = δ n * V₃ n)
    (hB : Tendsto (fun n ↦ B₂ n / B₃ n) l (𝓝 T))
    (hV₂ : Tendsto (fun n ↦ (α n) ^ r * V₂ n) l (𝓝 C₂))
    (hV₃ : Tendsto (fun n ↦ (α n) ^ (r + 1) * V₃ n) l (𝓝 C₃)) :
    Tendsto (fun n ↦ ((α n) ^ 2 * B₂ n + δ n * V₂ n) /
      (δ n * (α n) ^ (-r))) l (𝓝 (C₂ + C₃ * T)) := by
  have ht := hV₂.add (hV₃.mul hB)
  apply ht.congr'
  filter_upwards [hα, hδ, hB₃, hbalance] with n hn hdn hBn hbn
  have hpw : α n ^ (r + 1) = α n ^ r * α n := by
    rw [Real.rpow_add hn, Real.rpow_one]
  rw [Real.rpow_neg hn.le r, hpw]
  field_simp [hBn, hdn.ne', (Real.rpow_pos_of_pos hn r).ne']
  nlinarith [congrArg (fun t : ℝ ↦ (α n * B₂ n) * t) hbn]

/-- If two bias terms multiplied by the same power of an eventually positive family
tend to `D₂` and `D₃` with `D₃ ≠ 0`, their ratio tends to `D₂ / D₃`. -/
lemma bias_ratio_of_scaled_limits {ι : Type*} {l : Filter ι} {α B₂ B₃ : ι → ℝ} {u D₂ D₃ : ℝ}
    (hα : ∀ᶠ n in l, 0 < α n) (hD₃ : D₃ ≠ 0)
    (h₂ : Tendsto (fun n ↦ (α n) ^ u * B₂ n) l (𝓝 D₂))
    (h₃ : Tendsto (fun n ↦ (α n) ^ u * B₃ n) l (𝓝 D₃)) :
    Tendsto (fun n ↦ B₂ n / B₃ n) l (𝓝 (D₂ / D₃)) := by
  have ht := h₂.div h₃ hD₃
  apply ht.congr'
  filter_upwards [hα] with n hn
  exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos hn u).ne'

/-- A ratio with eventually nonnegative numerator and positive denominator tends
to one if it eventually zeros the balance and the balance has the strict sign
of `t - 1` uniformly outside every sufficiently small neighborhood of one. -/
lemma div_tendsto_one_of_eventual_sign_gap
    {ι : Type*} {l : Filter ι} {α β : ι → ℝ} {B : ι → ℝ → ℝ}
    (h_alpha_nonneg : ∀ᶠ n in l, 0 ≤ α n)
    (h_beta_pos : ∀ᶠ n in l, 0 < β n)
    (h_balance_zero : ∀ᶠ n in l, B n (α n / β n) = 0)
    (h_sign_gap : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ᶠ n in l, ∀ t : ℝ, 0 ≤ t → ε ≤ dist t 1 → 0 < (t - 1) * B n t) :
    Tendsto (fun n ↦ α n / β n) l (𝓝 1) := by
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  let δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  filter_upwards [h_alpha_nonneg, h_beta_pos, h_balance_zero,
    h_sign_gap δ hδ_pos hδ_lt_one] with n hα hβ hzero hgap
  have hdist : dist (α n / β n) 1 < δ := by
    by_contra! hfar
    have hstrict := hgap (α n / β n) (div_nonneg hα hβ.le) hfar
    simp [hzero] at hstrict
  exact lt_of_lt_of_le hdist (min_le_left _ _)

end TikhonovEstimation

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stopping bounds from exponential gap comparisons

Taking logarithms of a one-step exponential bound on a positive successor gap
gives an upper bound on the step count in terms of the prefactor and the ratio
of adjacent gaps. The specialized bounds use scale `√Qf` and include a
stopping-index estimate when the previous internal value is bounded below by a
positive accuracy threshold.
-/

public section

namespace Real

/-- A one-step exponential gap comparison with positive scale `s`, prefactor `c`, and
successor gap `next` bounds the index `t` by the offset `b` plus the scaled logarithms of
`c` and `prev / next`. The comparison itself forces the preceding gap `prev` to be positive.

Multiplying by the inverse exponential factor and dividing by `next` permits taking
logarithms and splitting the product into the prefactor and gap ratio. -/
theorem le_add_mul_logs_of_le_exp_gap {b s c t prev next : ℝ}
    (hs : 0 < s) (hc : 0 < c) (hnext : 0 < next)
    (hgap : next ≤ c * Real.exp (-((t - b) / s)) * prev) :
    t ≤ b + s * Real.log c + s * Real.log (prev / next) := by
  let a := (t - b) / s
  have hprev : 0 < prev :=
    pos_of_mul_pos_right (hnext.trans_le hgap) (mul_pos hc (Real.exp_pos _)).le
  have hratio : 0 < prev / next := div_pos hprev hnext
  have hcancel : Real.exp a * Real.exp (-a) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hscaled : Real.exp a * next ≤ c * prev := calc
    Real.exp a * next ≤ Real.exp a * (c * Real.exp (-a) * prev) :=
      mul_le_mul_of_nonneg_left hgap (Real.exp_pos a).le
    _ = c * (Real.exp a * Real.exp (-a)) * prev := by ring
    _ = c * prev := by rw [hcancel, mul_one]
  have hexp : Real.exp a ≤ c * (prev / next) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hnext).2 hscaled
  have hlog := (Real.le_log_iff_exp_le (mul_pos hc hratio)).2 hexp
  rw [Real.log_mul hc.ne' hratio.ne'] at hlog
  calc
    t = b + (t - b) := by ring
    _ ≤ b + (Real.log c + Real.log (prev / next)) * s :=
      add_le_add_right ((div_le_iff₀ hs).1 hlog) b
    _ = b + s * Real.log c + s * Real.log (prev / next) := by ring

/-- For `Qf > 1` and `κ > 0`, suppose that at every index `k ≤ N` the successor gap
`Δ (k + 1)` is positive and bounded by
`(2 * (Qf - 1) / κ) * exp (-((j k - 1) / √Qf)) * Δ k`. Then the stopping index
`j k` is at most `1` plus `√Qf` times the sum of the logarithms of the prefactor
`2 * (Qf - 1) / κ` and the gap ratio `Δ k / Δ (k + 1)`. -/
theorem stoppingIndex_le_one_add_sqrt_mul_logs
    (Qf κ : ℝ) (N : ℕ) (j Δ : ℕ → ℝ)
    (hQf : 1 < Qf) (hκ : 0 < κ)
    (hΔ_succ_pos : ∀ ⦃k : ℕ⦄, k ≤ N → 0 < Δ (k + 1))
    (hΔ_succ_bound :
      ∀ ⦃k : ℕ⦄, k ≤ N →
        Δ (k + 1) ≤
          (2 * (Qf - 1) / κ) *
            Real.exp (-((j k - 1) / Real.sqrt Qf)) *
            Δ k)
    {k : ℕ} (hk : k ≤ N) :
    j k ≤
      1 + Real.sqrt Qf * Real.log (2 * (Qf - 1) / κ) +
        Real.sqrt Qf * Real.log (Δ k / Δ (k + 1)) := by
  exact le_add_mul_logs_of_le_exp_gap
    (Real.sqrt_pos.mpr (lt_trans zero_lt_one hQf))
    (div_pos (mul_pos two_pos (sub_pos.mpr hQf)) hκ)
    (hΔ_succ_pos hk) (hΔ_succ_bound hk)

/-- Let `Qf > 1`, `κ > 0`, and `ε > 0`. If `jStar = jPrev + 1` and
`ε ≤ previousInternalValue ≤ ((Qf - 1) / κ) * objectiveGap`, with the latter
bounded by `(2 * (Qf - 1) / κ) * exp (-(jPrev / √Qf)) * ΔNext`, then
`jStar ≤ 1 + √Qf * log ((2 * (Qf - 1) * ΔNext) / (κ * ε))`.
The comparison chain also forces the terminal gap `ΔNext` to be positive. -/
theorem accuracyStoppingIndex_le_one_add_sqrt_mul_log
    (Qf κ ε ΔNext : ℝ) (jStar jPrev : ℕ)
    {previousInternalValue objectiveGap : ℝ}
    (hQf : 1 < Qf) (hκ : 0 < κ) (hε : 0 < ε)
    (hjStar : jStar = jPrev + 1)
    (hLower : ε ≤ previousInternalValue)
    (hMiddle : previousInternalValue ≤ ((Qf - 1) / κ) * objectiveGap)
    (hUpper :
      ((Qf - 1) / κ) * objectiveGap ≤
        (2 * (Qf - 1) / κ) * Real.exp (-((jPrev : ℝ) / Real.sqrt Qf)) * ΔNext) :
    (jStar : ℝ) ≤
      1 + Real.sqrt Qf * Real.log ((2 * (Qf - 1) * ΔNext) / (κ * ε)) := by
  let c : ℝ := 2 * (Qf - 1) / κ
  let j : ℕ → ℝ := fun _ ↦ jStar
  let Δ : ℕ → ℝ := fun k ↦ if k = 0 then ΔNext else ε
  have hΔ_pos : ∀ ⦃k : ℕ⦄, k ≤ 0 → 0 < Δ (k + 1) := by
    intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    simp [Δ, hε]
  have hjPrev : (jPrev : ℝ) = (jStar : ℝ) - 1 := by
    norm_num [hjStar]
  have hstep_bound :
      ε ≤
        c *
          Real.exp (-(((jStar : ℝ) - 1) / Real.sqrt Qf)) *
          ΔNext := by
    calc
      ε ≤ previousInternalValue := hLower
      _ ≤ ((Qf - 1) / κ) * objectiveGap := hMiddle
      _ ≤ c * Real.exp (-((jPrev : ℝ) / Real.sqrt Qf)) * ΔNext := by
            simpa [c] using hUpper
      _ = c * Real.exp (-(((jStar : ℝ) - 1) / Real.sqrt Qf)) * ΔNext := by
            rw [hjPrev]
  have hΔ_succ_bound :
      ∀ ⦃k : ℕ⦄, k ≤ 0 →
        Δ (k + 1) ≤
          c *
            Real.exp (-((j k - 1) / Real.sqrt Qf)) *
            Δ k := by
    intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    simpa [j, Δ] using hstep_bound
  have hbound :
      j 0 ≤
        1 + Real.sqrt Qf * Real.log c +
          Real.sqrt Qf * Real.log (Δ 0 / Δ (0 + 1)) :=
    Real.stoppingIndex_le_one_add_sqrt_mul_logs
      Qf κ 0 j Δ hQf hκ hΔ_pos hΔ_succ_bound (by simp)
  have hQf_sub_pos : 0 < Qf - 1 := sub_pos.mpr hQf
  have hconst_pos : 0 < c := by
    dsimp [c]
    exact div_pos (mul_pos (show (0 : ℝ) < 2 by norm_num) hQf_sub_pos) hκ
  have hterminal_pos :
      0 < c * Real.exp (-((jPrev : ℝ) / Real.sqrt Qf)) * ΔNext := by
    exact lt_of_lt_of_le hε <| le_trans hLower <| le_trans hMiddle hUpper
  have hterminal_factor_pos : 0 < c * Real.exp (-((jPrev : ℝ) / Real.sqrt Qf)) := by
    exact mul_pos hconst_pos (Real.exp_pos _)
  have hΔNext : 0 < ΔNext := by
    exact pos_of_mul_pos_right
      hterminal_pos
      hterminal_factor_pos.le
  have hratio_pos : 0 < ΔNext / ε := div_pos hΔNext hε
  have hlog : Real.log c + Real.log (ΔNext / ε) =
        Real.log ((2 * (Qf - 1) * ΔNext) / (κ * ε)) := by
    calc
      Real.log c + Real.log (ΔNext / ε) =
          Real.log (c * (ΔNext / ε)) := by
            symm
            rw [Real.log_mul hconst_pos.ne' hratio_pos.ne']
      _ = Real.log ((2 * (Qf - 1) * ΔNext) / (κ * ε)) := by
            congr 1
            dsimp [c]
            field_simp [hκ.ne', hε.ne']
  calc
    (jStar : ℝ) ≤
        1 + Real.sqrt Qf * Real.log c +
          Real.sqrt Qf * Real.log (ΔNext / ε) := by
            simpa [c, j, Δ] using hbound
    _ = 1 + Real.sqrt Qf * (Real.log c + Real.log (ΔNext / ε)) := by
          ring
    _ = 1 + Real.sqrt Qf * Real.log ((2 * (Qf - 1) * ΔNext) / (κ * ε)) := by
          rw [hlog]
end Real

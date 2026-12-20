/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convergence.GeometricRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric bounds for level-method exact values

Comparisons between successive exact and estimated level values give
a one-step factor of `1 / (2 (1 - ε))` for the selected exact values.
An initial estimate bounded by the initial level gap gives a
pointwise geometric bound. When `0 < ε < 1 / 2`, a logarithmic
iteration threshold ensures that the selected exact value is at most
`ε`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 3.
-/

public section

namespace LevelMethod

universe u v

variable {χ : Type u} {ι : Type v}

/-- Suppose `ε < 1`, each selected estimate bounds `(1 - ε)` times its exact value, and
the estimate at the next selector and current threshold lies between twice the next estimate
and the current exact value. If the initial estimate is at most `t 0 - tStar`, the selected
exact values have a geometric upper bound with rate parameter `1 - (2 * (1 - ε))⁻¹` and
coefficient `(t 0 - tStar) / (1 - ε)`. Strict contraction requires `ε < 1 / 2`. -/
theorem hasGeometricRateOfConvergence_selected_exact_value
    {ε tStar : ℝ} {X : χ} {t : ℕ → ℝ} {j : ℕ → ι}
    {exactValue estimatedValue : ι → χ → ℝ → ℝ}
    (hε : ε < 1)
    (hestimated_ge :
      ∀ k : ℕ,
        estimatedValue (j k) X (t k) ≥ (1 - ε) * exactValue (j k) X (t k))
    (hestimated_prev_ge_two_curr :
      ∀ k : ℕ,
        estimatedValue (j (k + 1)) X (t k) ≥
          2 * estimatedValue (j (k + 1)) X (t (k + 1)))
    (hexact_prev_ge_estimated_prev :
      ∀ k : ℕ,
        exactValue (j k) X (t k) ≥ estimatedValue (j (k + 1)) X (t k))
    (hestimated0_le_gap :
      estimatedValue (j 0) X (t 0) ≤ t 0 - tStar) :
    HasGeometricRateOfConvergence
      (fun k ↦ exactValue (j k) X (t k))
      (1 - (2 * (1 - ε))⁻¹)
      ((t 0 - tStar) / (1 - ε)) := by
  let gap : ℕ → ℝ := fun k ↦ exactValue (j k) X (t k)
  let β : ℝ := 1 / (2 * (1 - ε))
  have hone_sub_epsilon_pos : 0 < 1 - ε := sub_pos.mpr hε
  have hdouble_pos : 0 < (2 * (1 - ε) : ℝ) := by
    nlinarith
  have hβ_nonneg : 0 ≤ β := by
    dsimp [β]
    positivity
  have hstep :
      ∀ k : ℕ, gap (k + 1) ≤ β * gap k := by
    intro k
    dsimp [gap, β]
    have hscaled :
        (2 * (1 - ε)) * exactValue (j (k + 1)) X (t (k + 1)) ≤
          exactValue (j k) X (t k) := by
      calc
        (2 * (1 - ε)) * exactValue (j (k + 1)) X (t (k + 1))
            = 2 * ((1 - ε) * exactValue (j (k + 1)) X (t (k + 1))) := by ring
        _ ≤ 2 * estimatedValue (j (k + 1)) X (t (k + 1)) := by
          nlinarith [hestimated_ge (k + 1)]
        _ ≤ estimatedValue (j (k + 1)) X (t k) := by
          exact hestimated_prev_ge_two_curr k
        _ ≤ exactValue (j k) X (t k) := by
          exact hexact_prev_ge_estimated_prev k
    have hdiv :
        exactValue (j (k + 1)) X (t (k + 1)) ≤
          exactValue (j k) X (t k) / (2 * (1 - ε)) := by
      refine (le_div_iff₀ hdouble_pos).2 ?_
      simpa [mul_comm, mul_left_comm, mul_assoc] using hscaled
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv
  have hgap0_le :
      gap 0 ≤ (t 0 - tStar) / (1 - ε) := by
    dsimp [gap]
    have hscaled :
        (1 - ε) * exactValue (j 0) X (t 0) ≤ t 0 - tStar := by
      calc
        (1 - ε) * exactValue (j 0) X (t 0) ≤ estimatedValue (j 0) X (t 0) := by
          exact hestimated_ge 0
        _ ≤ t 0 - tStar := hestimated0_le_gap
    refine (le_div_iff₀ hone_sub_epsilon_pos).2 ?_
    simpa [mul_comm] using hscaled
  have hgap_rate :
      HasGeometricRateOfConvergence gap (1 - β) ((t 0 - tStar) / (1 - ε)) := by
    have hq₁ : 1 - β ≤ 1 := by
      linarith
    refine HasGeometricRateOfConvergence.of_step_bound hq₁ hgap0_le ?_
    intro k
    calc
      gap (k + 1) ≤ β * gap k := hstep k
      _ = (1 - (1 - β)) * gap k := by ring
  simpa only [gap, β, one_div] using hgap_rate

/-- For `ε < 1`, suppose the selected estimates dominate the exact values scaled by `1 - ε`,
the mixed estimate lies between twice the next estimate and the current exact value, and the
initial estimate is bounded by `t 0 - tStar`. At every index the selected exact value is bounded
by the scaled initial gap times the corresponding power of `1 / (2 * (1 - ε))`. This multiplier
is strictly less than one when `ε < 1 / 2`. -/
theorem selected_exact_value_le_geometric_bound
    {ε tStar : ℝ} {X : χ} {t : ℕ → ℝ} {j : ℕ → ι}
    {exactValue estimatedValue : ι → χ → ℝ → ℝ}
    (hε : ε < 1)
    (hestimated_ge :
      ∀ k : ℕ,
        estimatedValue (j k) X (t k) ≥ (1 - ε) * exactValue (j k) X (t k))
    (hestimated_prev_ge_two_curr :
      ∀ k : ℕ,
        estimatedValue (j (k + 1)) X (t k) ≥
          2 * estimatedValue (j (k + 1)) X (t (k + 1)))
    (hexact_prev_ge_estimated_prev :
      ∀ k : ℕ,
        exactValue (j k) X (t k) ≥ estimatedValue (j (k + 1)) X (t k))
    (hestimated0_le_gap :
      estimatedValue (j 0) X (t 0) ≤ t 0 - tStar)
    (k : ℕ) :
    exactValue (j k) X (t k) ≤
      ((t 0 - tStar) / (1 - ε)) * ((1 / (2 * (1 - ε))) ^ k) := by
  have hrate :=
    hasGeometricRateOfConvergence_selected_exact_value
      hε hestimated_ge hestimated_prev_ge_two_curr hexact_prev_ge_estimated_prev hestimated0_le_gap
  simpa only [sub_sub_cancel, one_div] using hrate.bound k

/-- Suppose the selected exact values `exactValue (j k) X (t k)` are bounded at every index
by `(t 0 - tStar) / (1 - ε)` times the `k`-th power of `1 / (2 * (1 - ε))`. If the
tolerance `ε` is positive and `1 < 2 * (1 - ε)`, the selected exact value at the natural
ceiling of `log ((t 0 - tStar) / ((1 - ε) * ε)) / log (2 * (1 - ε))` is at most `ε`. -/
theorem selected_exact_value_le_at_natCeil_log_threshold
    {ε tStar : ℝ} {X : χ} {t : ℕ → ℝ} {j : ℕ → ι}
    {exactValue : ι → χ → ℝ → ℝ}
    (hε : 0 < ε)
    (hε_contract : 1 < 2 * (1 - ε))
    (hgeom :
      ∀ k : ℕ,
        exactValue (j k) X (t k) ≤
          ((t 0 - tStar) / (1 - ε)) * ((1 / (2 * (1 - ε))) ^ k)) :
    exactValue
        (j ⌈Real.log ((t 0 - tStar) / ((1 - ε) * ε)) / Real.log (2 * (1 - ε))⌉₊)
        X
        (t ⌈Real.log ((t 0 - tStar) / ((1 - ε) * ε)) / Real.log (2 * (1 - ε))⌉₊) ≤
      ε := by
  let b : ℝ := 2 * (1 - ε)
  let c : ℝ := (t 0 - tStar) / (1 - ε)
  have hrate :
      HasGeometricRateOfConvergence (fun k ↦ exactValue (j k) X (t k)) (1 - b⁻¹) c := by
    intro k
    simpa only [sub_sub_cancel, one_div, b, c] using hgeom k
  have hcontract : 1 < (1 - (1 - b⁻¹))⁻¹ := by
    simpa only [sub_sub_cancel, inv_inv, b] using hε_contract
  simpa only [HasGeometricRateOfConvergence.iterationThreshold, sub_sub_cancel, inv_inv,
    Real.logb, c, div_div, b] using
    HasGeometricRateOfConvergence.le_target_at_natCeil_iterationThreshold hrate hcontract hε

end LevelMethod

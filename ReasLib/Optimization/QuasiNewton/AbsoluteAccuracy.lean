/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ReasLib.Optimization.QuasiNewton.IterationBounds

/-!
# Absolute accuracy from mixed-accuracy iteration bounds

For positive `L`, `R`, and target error `ε`, choosing the mixed-accuracy
parameter `δ = ε / (ε + 2 L R)` makes the first term in the objective-gap
bound equal to `ε / 2`. The logarithmic iteration threshold bounds the
remaining term by `ε / 2`. The module gives a closed form for the threshold
and compares it with the dimension-independent bound
`(1 + 2 L R / ε)² / 2`.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, 2nd ed. (2018), Chapter 7.
-/

@[expose] public section

noncomputable section

universe u

namespace QuasiNewton

/-- The parameter `δ(ε) = ε / (ε + 2 L R)` used to convert the mixed-accuracy estimate into an
absolute-accuracy estimate. -/
abbrev absoluteAccuracyDelta
    (ε L R : ℝ) : ℝ :=
  ε / (ε + 2 * L * R)

-- Proof sketch: unfold `absoluteAccuracyDelta`; the right-hand side is exactly the
-- defining formula for `δ(ε)`.
/-- Expanding `absoluteAccuracyDelta ε L R` recovers the formula
`ε / (ε + 2 L R)`. -/
theorem absoluteAccuracyDelta_def
    (ε L R : ℝ) :
    absoluteAccuracyDelta ε L R =
      ε / (ε + 2 * L * R) := rfl

/-- The iteration threshold
`T_n(ε) = (n / δ(ε)) * log (1 + LR / (n ε (1 - δ(ε))))`. -/
abbrev absoluteAccuracyIterationBound
    (n : ℕ+) (ε L R : ℝ) : ℝ :=
  let δ := absoluteAccuracyDelta ε L R
  ((n : ℝ) / δ) * Real.log (1 + (L * R) / ((n : ℝ) * ε * (1 - δ)))

-- Proof sketch: unfold `absoluteAccuracyIterationBound`; the result is exactly the
-- definition of `T_n(ε)` written in terms of `δ(ε)`.
/-- Expanding `absoluteAccuracyIterationBound n ε L R` recovers the formula
`(n / δ(ε)) * log (1 + LR / (n ε (1 - δ(ε))))`. -/
theorem absoluteAccuracyIterationBound_def
    (n : ℕ+) (ε L R : ℝ) :
    absoluteAccuracyIterationBound n ε L R =
      let δ := absoluteAccuracyDelta ε L R
      ((n : ℝ) / δ) * Real.log (1 + (L * R) / ((n : ℝ) * ε * (1 - δ))) := rfl

-- Proof sketch: substitute `δ(ε) = ε / (ε + 2 L R)`, simplify
-- `1 - δ(ε) = 2 L R / (ε + 2 L R)` and
-- `(n / δ(ε)) = n * (1 + 2 L R / ε)`, then rewrite the logarithm argument accordingly. The
-- cancellation in the logarithm denominator only needs `L * R ≠ 0`, while the positivity input
-- is exactly `ε > 0` and `ε + 2 L R > 0`.
/-- Rewriting `T_n(ε)` using the explicit formula for `δ(ε)` gives the closed form
`n (1 + 2LR / ε) log (1 + (ε + 2LR) / (2 n ε))` whenever `ε > 0`,
`ε + 2LR > 0`, and `LR ≠ 0`. -/
theorem absoluteAccuracyIterationBound_eq_closedForm
    (n : ℕ+) {ε L R : ℝ} (hε : 0 < ε) (hsum : 0 < ε + 2 * L * R) (hLR : L * R ≠ 0) :
    absoluteAccuracyIterationBound n ε L R =
      (n : ℝ) * (1 + (2 * L * R) / ε) *
        Real.log (1 + (ε + 2 * L * R) / (2 * (n : ℝ) * ε)) := by
  have hn : 0 < (n : ℝ) := by
    exact_mod_cast n.2
  have htwoLR : 2 * L * R ≠ 0 := by
    rw [show 2 * L * R = (2 : ℝ) * (L * R) by ring]
    exact mul_ne_zero (by norm_num) hLR
  have hsub : 1 - absoluteAccuracyDelta ε L R = (2 * L * R) / (ε + 2 * L * R) := by
    rw [absoluteAccuracyDelta_def]
    field_simp [hsum.ne']
    ring
  have hfactor : (n : ℝ) / absoluteAccuracyDelta ε L R =
      (n : ℝ) * (1 + (2 * L * R) / ε) := by
    rw [absoluteAccuracyDelta_def]
    field_simp [hε.ne', hsum.ne']
  have harg : (L * R) / ((n : ℝ) * ε * (1 - absoluteAccuracyDelta ε L R)) =
      (ε + 2 * L * R) / (2 * (n : ℝ) * ε) := by
    rw [hsub]
    field_simp [hn.ne', hε.ne', hsum.ne', htwoLR, (mul_ne_zero_iff.mp hLR).1,
      (mul_ne_zero_iff.mp hLR).2]
  rw [absoluteAccuracyIterationBound_def]
  dsimp only
  rw [hfactor, harg]

-- Proof sketch: set `δ := δ(ε) = ε / (ε + 2 L R)`. The identity
-- `L R * δ / (1 - δ) = ε / 2` gives half of the target accuracy budget. The lower bound
-- `k ≥ T_n(ε)` implies
-- `exp (δ (k + 1) / n) - 1 ≥ LR / (n ε (1 - δ))`, so the remaining exponential term is at most
-- `ε / 2`. Adding the two contributions yields `φ xkStar - φStar ≤ ε`, hence
-- `φ xkStar ≤ φStar + ε`.
/-- For positive `L`, `R`, and `ε`, the mixed-accuracy gap estimate with
`δ = ε / (ε + 2LR)` gives `φ xkStar ≤ φStar + ε` whenever the iteration index `k`
is at least the threshold `T_n(ε)`. -/
theorem absolute_accuracy_of_iteration_bound
    {X : Type u} (φ : X → ℝ) (xkStar : X) (φStar : ℝ)
    (n : ℕ+) (k : ℕ) (L R ε : ℝ)
    (hL : 0 < L) (hR : 0 < R) (hε : 0 < ε)
    (hgap :
      φ xkStar - φStar ≤
        let δ := absoluteAccuracyDelta ε L R
        L * R *
          (δ / (1 - δ) +
            1 /
              (2 * (n : ℝ) *
                (Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) - 1) *
                (1 - δ))))
    (hk :
      absoluteAccuracyIterationBound n ε L R ≤ (k : ℝ)) :
    φ xkStar ≤ φStar + ε := by
  let δ := absoluteAccuracyDelta ε L R
  let a : ℝ := (L * R) / ((n : ℝ) * ε * (1 - δ))
  let e : ℝ := Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) - 1
  change φ xkStar - φStar ≤
    L * R * (δ / (1 - δ) + 1 / (2 * (n : ℝ) * e * (1 - δ))) at hgap
  have hn : 0 < (n : ℝ) := by
    exact_mod_cast n.2
  have hsum : 0 < ε + 2 * L * R := by positivity
  have hδ_pos : 0 < δ := div_pos hε hsum
  have hsub : 1 - δ = (2 * L * R) / (ε + 2 * L * R) := by
    change 1 - ε / (ε + 2 * L * R) = _
    field_simp [hsum.ne']
    ring
  have h_one_sub_δ_pos : 0 < 1 - δ := by
    rw [hsub]
    positivity
  have ha_pos : 0 < a := by
    dsimp only [a]
    positivity
  have hfirst_eq : L * R * (δ / (1 - δ)) = ε / 2 := by
    rw [hsub]
    change L * R * (ε / (ε + 2 * L * R) / ((2 * L * R) / (ε + 2 * L * R))) = _
    field_simp [hsum.ne', hL.ne', hR.ne']
  change ((n : ℝ) / δ) * Real.log (1 + a) ≤ (k : ℝ) at hk
  have hk_div : Real.log (1 + a) ≤ (k : ℝ) / ((n : ℝ) / δ) :=
    (le_div_iff₀ (div_pos hn hδ_pos)).2 (by simpa only [mul_comm] using hk)
  have hk_log : Real.log (1 + a) ≤ δ * (k : ℝ) / (n : ℝ) := by
    convert hk_div using 1
    field_simp [hn.ne', hδ_pos.ne']
  have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_succ k
  have hk_log_succ : Real.log (1 + a) ≤ δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ) :=
    hk_log.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk_le hδ_pos.le) hn.le)
  have h_exp_le : 1 + a ≤ Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) :=
    (Real.log_le_iff_le_exp (by positivity)).1 hk_log_succ
  have ha_le_e : a ≤ e := by
    dsimp only [e]
    linarith
  have he_pos : 0 < e := lt_of_lt_of_le ha_pos ha_le_e
  have hden_lower : (2 * L * R) / ε ≤ 2 * (n : ℝ) * e * (1 - δ) := by
    calc
      (2 * L * R) / ε = 2 * (n : ℝ) * a * (1 - δ) := by
        dsimp only [a]
        field_simp [hε.ne', hn.ne', h_one_sub_δ_pos.ne']
      _ ≤ 2 * (n : ℝ) * e * (1 - δ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ha_le_e (by positivity)) h_one_sub_δ_pos.le
  have hsecond_le :
      L * R * (1 / (2 * (n : ℝ) * e * (1 - δ))) ≤ ε / 2 := by
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity)).2
    calc
      L * R = ε / 2 * ((2 * L * R) / ε) := by
        field_simp [hε.ne']
      _ ≤ ε / 2 * (2 * (n : ℝ) * e * (1 - δ)) :=
        mul_le_mul_of_nonneg_left hden_lower (by positivity)
  rw [mul_add, hfirst_eq] at hgap
  linarith

/-- The dimension-free comparison bound
`T_∞(ε) = (1 / 2) (1 + 2 L R / ε)^2` for the absolute-accuracy iteration threshold. -/
abbrev absoluteAccuracyUniformBound (L R ε : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 + 2 * L * R / ε) ^ 2

/-- Expanding the dimension-free absolute-accuracy bound gives
`(1 / 2) (1 + 2 L R / ε)^2`. -/
theorem absoluteAccuracyUniformBound_def (L R ε : ℝ) :
    absoluteAccuracyUniformBound L R ε = (1 / 2 : ℝ) * (1 + 2 * L * R / ε) ^ 2 := rfl

/-- For positive dimension `n` and `ε > 0`, positivity of the logarithmic parameter
`1 + 2 L R / ε`, equivalently `ε + 2 L R > 0`, makes the finite-dimensional absolute-accuracy
threshold `T_n(ε)` strictly smaller than `T_∞(ε) = (1 / 2) (1 + 2 L R / ε)^2`. -/
theorem absoluteAccuracyIterationBound_lt_uniformBound
    (n : ℕ+) (L R ε : ℝ) (hε : 0 < ε) (hsum : 0 < ε + 2 * L * R) :
    absoluteAccuracyIterationBound n ε L R < absoluteAccuracyUniformBound L R ε := by
  by_cases hLR : L * R = 0
  · have htwoLR : 2 * L * R = 0 := by
      rw [mul_assoc, hLR, mul_zero]
    have hδ : absoluteAccuracyDelta ε L R = 1 := by
      rw [absoluteAccuracyDelta_def, htwoLR, add_zero, div_self hε.ne']
    have hfinite : absoluteAccuracyIterationBound n ε L R = 0 := by
      rw [absoluteAccuracyIterationBound_def]
      simp only [hδ, sub_self, mul_zero, div_zero, add_zero, Real.log_one]
    have huniform : absoluteAccuracyUniformBound L R ε = (1 / 2 : ℝ) := by
      rw [absoluteAccuracyUniformBound_def, htwoLR]
      simp
    rw [hfinite, huniform]
    norm_num
  · let C : ℝ := (ε + 2 * L * R) / (2 * ε)
    have hn : 0 < (n : ℝ) := by exact_mod_cast n.2
    have hδ : 0 < absoluteAccuracyDelta ε L R := div_pos hε hsum
    have hC : 0 < C := div_pos hsum (by positivity)
    have harg : C / (n : ℝ) = (ε + 2 * L * R) / (2 * (n : ℝ) * ε) := by
      dsimp [C]
      field_simp [hε.ne', hn.ne']
    have hfactor : (n : ℝ) / absoluteAccuracyDelta ε L R =
        (n : ℝ) * (1 + 2 * L * R / ε) := by
      rw [absoluteAccuracyDelta_def]
      field_simp [hε.ne', hsum.ne']
    calc
      absoluteAccuracyIterationBound n ε L R =
          ((n : ℝ) / absoluteAccuracyDelta ε L R) * Real.log (1 + C / (n : ℝ)) := by
            rw [absoluteAccuracyIterationBound_eq_closedForm n hε hsum hLR, hfactor, harg]
      _ < C / absoluteAccuracyDelta ε L R :=
        scaled_log_iteration_lt (n : ℝ) (absoluteAccuracyDelta ε L R) C hn hδ hC
      _ = absoluteAccuracyUniformBound L R ε := by
        rw [absoluteAccuracyDelta_def, absoluteAccuracyUniformBound_def]
        dsimp [C]
        field_simp [hε.ne', hsum.ne']

end QuasiNewton
end
end

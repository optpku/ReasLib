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

/-!
# Iteration bounds for mixed and relative accuracy

This module defines logarithmic iteration thresholds that depend on the
dimension and compares them with dimension-independent bounds using
`log (1 + x) < x` for `x > 0`. When the reference value `fStar` is positive
and `0 < δ < 1 / 2`, reaching the relative-scale threshold converts the
assumed mixed scalar estimate into the upper relative guarantee
`f x ≤ (1 + δ) fStar`.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, 2nd ed. (2018), Chapter 7.
-/

public section

noncomputable section

universe u

namespace QuasiNewton

/-- The logarithmic iteration budget with positive dimension scale `d`, accuracy scale `s`,
and coefficient `C` is strictly less than `C / s`. -/
theorem scaled_log_iteration_lt (d s C : ℝ) (hd : 0 < d) (hs : 0 < s) (hC : 0 < C) :
    (d / s) * Real.log (1 + C / d) < C / s := by
  have hx : 0 < C / d := div_pos hC hd
  have hpos : 0 < 1 + C / d := add_pos zero_lt_one hx
  have hne : 1 + C / d ≠ (1 : ℝ) := (lt_add_of_pos_right 1 hx).ne'
  have hlog : Real.log (1 + C / d) < C / d := by
    simpa using Real.log_lt_sub_one_of_pos hpos hne
  calc
    (d / s) * Real.log (1 + C / d) < (d / s) * (C / d) :=
      mul_lt_mul_of_pos_left hlog (div_pos hd hs)
    _ = C / s := by field_simp [hd.ne', hs.ne']

/-- The logarithmic mixed-accuracy iteration bound `N_n(ε, δ)` in positive natural dimension
`n`, with subgradient bound `L` and distance bound `R`. -/
abbrev mixedAccuracyIterationBound (n : ℕ+) (L R ε δ : ℝ) : ℝ :=
  (n : ℝ) / δ * Real.log (1 + (L ^ (2 : ℕ) * R ^ (2 : ℕ)) / (2 * (n : ℝ) * ε))

/-- The finite-dimensional mixed-accuracy iteration bound expands to
`(n / δ) log (1 + L² R² / (2 n ε))`. -/
theorem mixedAccuracyIterationBound_def (n : ℕ+) (L R ε δ : ℝ) :
    mixedAccuracyIterationBound n L R ε δ =
      (n : ℝ) / δ * Real.log (1 + (L ^ (2 : ℕ) * R ^ (2 : ℕ)) / (2 * (n : ℝ) * ε)) := rfl

/-- The dimension-free upper bound `N_∞(ε, δ) = L² R² / (2 ε δ)` for the mixed-accuracy
iteration count. -/
abbrev mixedAccuracyUniformBound (L R ε δ : ℝ) : ℝ :=
  (L ^ (2 : ℕ) * R ^ (2 : ℕ)) / (2 * ε * δ)

/-- The dimension-free mixed-accuracy iteration bound expands to `L² R² / (2 ε δ)`. -/
theorem mixedAccuracyUniformBound_def (L R ε δ : ℝ) :
    mixedAccuracyUniformBound L R ε δ =
      (L ^ (2 : ℕ) * R ^ (2 : ℕ)) / (2 * ε * δ) := rfl

/-- The mixed-accuracy iteration bound in positive natural dimension `n` is strictly less
than the dimension-free bound when `0 < ε`, `0 < δ`, and `L * R ≠ 0`. -/
theorem mixedAccuracyIterationBound_lt_uniformBound
    (n : ℕ+) (L R ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hLR : L * R ≠ 0) :
    mixedAccuracyIterationBound n L R ε δ < mixedAccuracyUniformBound L R ε δ := by
  let C : ℝ := (L ^ (2 : ℕ) * R ^ (2 : ℕ)) / (2 * ε)
  have hn : 0 < (n : ℝ) := by
    exact_mod_cast n.2
  have hC : 0 < C := by
    have hLsq : 0 < L ^ (2 : ℕ) := by
      simpa [pow_two] using mul_self_pos.mpr (left_ne_zero_of_mul hLR)
    have hRsq : 0 < R ^ (2 : ℕ) := by
      simpa [pow_two] using mul_self_pos.mpr (right_ne_zero_of_mul hLR)
    exact div_pos (mul_pos hLsq hRsq) (mul_pos two_pos hε)
  have harg : (L ^ (2 : ℕ) * R ^ (2 : ℕ)) / (2 * (n : ℝ) * ε) = C / (n : ℝ) := by
    dsimp [C]
    field_simp [hε.ne', hn.ne']
  calc
    mixedAccuracyIterationBound n L R ε δ = (n : ℝ) / δ * Real.log (1 + C / (n : ℝ)) := by
      rw [mixedAccuracyIterationBound_def, harg]
    _ < C / δ := scaled_log_iteration_lt (n : ℝ) δ C hn hδ hC
    _ = mixedAccuracyUniformBound L R ε δ := by
      rw [mixedAccuracyUniformBound_def]
      dsimp [C]
      field_simp [hε.ne', hδ.ne']

/-- The logarithmic relative-scale iteration bound `R_n(δ)` in positive natural dimension
`n`, with subgradient bound `L`, distance bound `R`, and optimal value `fStar`. -/
abbrev relativeScaleIterationBound
    (n : ℕ+) (δ L R fStar : ℝ) : ℝ :=
  ((n : ℝ) / δ) *
    Real.log
      (1 +
        ((L ^ (2 : ℕ) * R ^ (2 : ℕ)) /
          (δ * (1 - 2 * δ) * fStar ^ (2 : ℕ))) / (n : ℝ))

/-- The finite-dimensional relative-scale iteration bound expands to a logarithmic expression
with coefficient `L² R² / (δ (1 - 2δ) fStar²)` divided by the dimension inside the logarithm. -/
theorem relativeScaleIterationBound_def
    (n : ℕ+) (δ L R fStar : ℝ) :
    relativeScaleIterationBound n δ L R fStar =
      ((n : ℝ) / δ) *
        Real.log
          (1 +
            ((L ^ (2 : ℕ) * R ^ (2 : ℕ)) /
              (δ * (1 - 2 * δ) * fStar ^ (2 : ℕ))) / (n : ℝ)) := rfl

/-- The dimension-free bound `R_∞(δ) = L² R² / (δ² (1 - 2δ) fStar²)` for the
relative-scale iteration count. -/
abbrev relativeScaleUniformBound
    (δ L R fStar : ℝ) : ℝ :=
  (L ^ (2 : ℕ) * R ^ (2 : ℕ)) /
    (δ ^ (2 : ℕ) * (1 - 2 * δ) * fStar ^ (2 : ℕ))

/-- The dimension-free relative-scale iteration bound expands to
`L² R² / (δ² (1 - 2δ) fStar²)`. -/
theorem relativeScaleUniformBound_def
    (δ L R fStar : ℝ) :
    relativeScaleUniformBound δ L R fStar =
      (L ^ (2 : ℕ) * R ^ (2 : ℕ)) /
        (δ ^ (2 : ℕ) * (1 - 2 * δ) * fStar ^ (2 : ℕ)) := rfl

/-- When `δ ∈ (0, 1 / 2)` and `L`, `R`, and `fStar` are positive, the relative-scale
iteration bound in positive natural dimension is strictly below
`L² R² / (δ² (1 - 2δ) fStar²)`. -/
theorem relativeScaleIterationBound_lt_uniformBound
    (n : ℕ+) (δ L R fStar : ℝ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hL : 0 < L) (hR : 0 < R) (hfStar : 0 < fStar) :
    relativeScaleIterationBound n δ L R fStar <
      relativeScaleUniformBound δ L R fStar := by
  let C : ℝ :=
    (L ^ (2 : ℕ) * R ^ (2 : ℕ)) / (δ * (1 - 2 * δ) * fStar ^ (2 : ℕ))
  have hn : 0 < (n : ℝ) := by
    exact_mod_cast n.2
  have hscale : 0 < 1 - 2 * δ := by
    apply sub_pos.mpr
    simpa [mul_comm] using (lt_div_iff₀ (two_pos : (0 : ℝ) < 2)).1 hδ.2
  have hC : 0 < C :=
    div_pos (mul_pos (pow_pos hL 2) (pow_pos hR 2))
      (mul_pos (mul_pos hδ.1 hscale) (pow_pos hfStar 2))
  calc
    relativeScaleIterationBound n δ L R fStar =
        (n : ℝ) / δ * Real.log (1 + C / (n : ℝ)) := rfl
    _ < C / δ := scaled_log_iteration_lt (n : ℝ) δ C hn hδ.1 hC
    _ = relativeScaleUniformBound δ L R fStar := by
      rw [relativeScaleUniformBound_def]
      dsimp [C]
      field_simp [hδ.1.ne', hscale.ne', hfStar.ne'] <;>
        simp [pow_two, mul_assoc, mul_left_comm, mul_comm]

/-- Let `fStar > 0` and `δ ∈ (0, 1 / 2)`. If the mixed scalar estimate bounds
`(1 - δ) (f xkStar - fStar) fStar` by `δ fStar² / 2` plus the exponential remainder
`L² R² / (2 n (exp (δ (k + 1) / n) - 1))`, then reaching the logarithmic
relative-scale iteration threshold gives the upper relative accuracy bound
`f xkStar ≤ (1 + δ) * fStar`. -/
theorem upper_relative_accuracy_of_iteration_bound
    {X : Type u} (f : X → ℝ) (xkStar : X) (n : ℕ+) (δ L R fStar : ℝ) (k : ℕ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hfStar : 0 < fStar)
    (hEstimate :
      (1 - δ) * (f xkStar - fStar) * fStar ≤
        δ * ((1 / 2 : ℝ) * fStar ^ (2 : ℕ)) +
          (L ^ (2 : ℕ) * R ^ (2 : ℕ)) /
            (2 * (n : ℝ) * (Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) - 1)))
    (hk : relativeScaleIterationBound n δ L R fStar ≤ (k : ℝ)) :
    f xkStar ≤ (1 + δ) * fStar := by
  let x : ℝ :=
    ((L ^ (2 : ℕ) * R ^ (2 : ℕ)) /
      (δ * (1 - 2 * δ) * fStar ^ (2 : ℕ))) / (n : ℝ)
  let e : ℝ := Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) - 1
  have hn : 0 < (n : ℝ) := by
    exact_mod_cast n.2
  have h_one_sub_δ : 0 < 1 - δ := by
    linarith [hδ.2]
  have h_one_sub_two_δ : 0 < 1 - 2 * δ := by
    linarith [hδ.2]
  have hfStar_sq_pos : 0 < fStar ^ (2 : ℕ) := by
    positivity
  have hscale_pos : 0 < δ * (1 - 2 * δ) * fStar ^ (2 : ℕ) := by
    exact mul_pos (mul_pos hδ.1 h_one_sub_two_δ) hfStar_sq_pos
  have hk_log : Real.log (1 + x) ≤ δ * (k : ℝ) / (n : ℝ) := by
    have hratio_pos : 0 < (n : ℝ) / δ := by
      exact div_pos hn hδ.1
    rw [relativeScaleIterationBound_def] at hk
    have hk_mul : Real.log (1 + x) * ((n : ℝ) / δ) ≤ (k : ℝ) := by
      simpa [x, mul_comm, mul_left_comm, mul_assoc] using hk
    have hk_div : Real.log (1 + x) ≤ (k : ℝ) / ((n : ℝ) / δ) := by
      exact (le_div_iff₀ hratio_pos).2 hk_mul
    have hδ_ne : δ ≠ 0 := hδ.1.ne'
    have hn_ne : (n : ℝ) ≠ 0 := hn.ne'
    have hdiv_eq : (k : ℝ) / ((n : ℝ) / δ) = δ * (k : ℝ) / (n : ℝ) := by
      field_simp [hδ_ne, hn_ne]
    simpa [hdiv_eq] using hk_div
  have hk_step : δ * (k : ℝ) / (n : ℝ) ≤ δ * (((k + 1 : ℕ) : ℝ)) / (n : ℝ) := by
    have hk_cast : (k : ℝ) ≤ (((k + 1 : ℕ) : ℝ)) := by
      exact_mod_cast Nat.le_succ k
    have hδn_nonneg : 0 ≤ δ / (n : ℝ) := by
      exact (div_pos hδ.1 hn).le
    have hmul := mul_le_mul_of_nonneg_left hk_cast hδn_nonneg
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul
  have hx_nonneg : 0 ≤ x := by
    dsimp [x]
    positivity
  have hlog_arg_pos : 0 < 1 + x := by
    linarith
  have hx_le_e : x ≤ e := by
    have h_exp_bound : 1 + x ≤ Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) := by
      refine (Real.log_le_iff_le_exp hlog_arg_pos).1 ?_
      exact hk_log.trans hk_step
    linarith [h_exp_bound]
  have he_pos : 0 < e := by
    have harg_pos : 0 < δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ) := by
      have hk1_pos : 0 < (((k + 1 : ℕ) : ℝ)) := by
        positivity
      exact div_pos (mul_pos hδ.1 hk1_pos) hn
    have hexp_gt_one : 1 < Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) := by
      exact (Real.one_lt_exp_iff).2 harg_pos
    linarith
  have hscaled_le :
      (L ^ (2 : ℕ) * R ^ (2 : ℕ)) /
          (δ * (1 - 2 * δ) * fStar ^ (2 : ℕ)) ≤
        (n : ℝ) * e := by
    have hx_mul :
        (L ^ (2 : ℕ) * R ^ (2 : ℕ)) /
            (δ * (1 - 2 * δ) * fStar ^ (2 : ℕ)) ≤
          e * (n : ℝ) := by
      exact (div_le_iff₀ hn).1 (by
        simpa [x, e, mul_comm, mul_left_comm, mul_assoc] using hx_le_e)
    simpa [mul_comm] using hx_mul
  have hnum_le :
      L ^ (2 : ℕ) * R ^ (2 : ℕ) ≤
        (n : ℝ) * e * (δ * (1 - 2 * δ) * fStar ^ (2 : ℕ)) := by
    exact (div_le_iff₀ hscale_pos).1 hscaled_le
  have hremainder :
      (L ^ (2 : ℕ) * R ^ (2 : ℕ)) / (2 * (n : ℝ) * e) ≤
        δ * (1 - 2 * δ) * fStar ^ (2 : ℕ) / 2 := by
    have hden_pos : 0 < 2 * (n : ℝ) * e := by
      exact mul_pos (by positivity) he_pos
    refine (div_le_iff₀ hden_pos).2 ?_
    nlinarith [hnum_le]
  have hmain :
      (1 - δ) * (f xkStar - fStar) * fStar ≤
        δ * (1 - δ) * fStar ^ (2 : ℕ) := by
    have hEstimate' :
        (1 - δ) * (f xkStar - fStar) * fStar ≤
          δ * ((1 / 2 : ℝ) * fStar ^ (2 : ℕ)) +
            (L ^ (2 : ℕ) * R ^ (2 : ℕ)) / (2 * (n : ℝ) * e) := by
      simpa [e] using hEstimate
    have hsum :
        δ * ((1 / 2 : ℝ) * fStar ^ (2 : ℕ)) +
            (L ^ (2 : ℕ) * R ^ (2 : ℕ)) / (2 * (n : ℝ) * e) ≤
          δ * (1 - δ) * fStar ^ (2 : ℕ) := by
      nlinarith [hremainder]
    exact hEstimate'.trans hsum
  have hfactor_pos : 0 < (1 - δ) * fStar := by
    exact mul_pos h_one_sub_δ hfStar
  have hgap_div :
      f xkStar - fStar ≤
        (δ * (1 - δ) * fStar ^ (2 : ℕ)) / ((1 - δ) * fStar) := by
    refine (le_div_iff₀ hfactor_pos).2 ?_
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmain
  have hgap : f xkStar - fStar ≤ δ * fStar := by
    have h_one_sub_δ_ne : 1 - δ ≠ 0 := h_one_sub_δ.ne'
    have hfStar_ne : fStar ≠ 0 := hfStar.ne'
    have hdiv_eq :
        (δ * (1 - δ) * fStar ^ (2 : ℕ)) / ((1 - δ) * fStar) = δ * fStar := by
      field_simp [h_one_sub_δ_ne, hfStar_ne]
    simpa [hdiv_eq] using hgap_div
  nlinarith [hgap]

end QuasiNewton

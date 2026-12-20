/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Inverse-eighth objective-gap bound

An upper bound on the objective gap by a constant times the eighth power of
the distance to a reference point combines with an inverse-linear distance
bound to give an explicit `N⁻⁸` estimate. The lemma isolates this scalar
calculation for the iterate `x (N + 1)`.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, 2nd ed. (2018), Chapter 4.
-/

universe u

variable {E : Type u} [NormedAddCommGroup E]

/-- For a positive index `N` and positive `σ₂`, an objective gap at `x (N + 1)`
bounded by `3^9 * L3^4 / (2 * σ₂^3)` times the eighth power of the distance to
`xStar` decays as `N⁻⁸` when that distance is at most `3 * R / N`. -/
public theorem gap_le_inverse_eighth_of_norm_le
    (f : E → ℝ) (x : ℕ → E) (xStar : E) (σ₂ : ℝ) (L3 R : NNReal) (N : ℕ)
    (hσ₂ : 0 < σ₂)
    (hN : 0 < N)
    (hgap_upper :
      f (x (N + 1)) - f xStar ≤
        (((3 : ℝ) ^ (9 : ℕ)) * (L3 : ℝ) ^ (4 : ℕ) / (2 * σ₂ ^ (3 : ℕ))) *
          ‖x (N + 1) - xStar‖ ^ (8 : ℕ))
    (hdistance_decay :
      ‖x (N + 1) - xStar‖ ≤ 3 * (R : ℝ) / (N : ℝ)) :
    f (x (N + 1)) - f xStar ≤
      (((3 : ℝ) ^ (17 : ℕ)) * (L3 : ℝ) ^ (4 : ℕ) * (R : ℝ) ^ (8 : ℕ)) /
        (2 * σ₂ ^ (3 : ℕ) * (N : ℝ) ^ (8 : ℕ)) := by
  have hN_real : 0 < (N : ℝ) := by
    exact_mod_cast hN
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_real
  let coeff : ℝ := (((3 : ℝ) ^ (9 : ℕ)) * (L3 : ℝ) ^ (4 : ℕ) / (2 * σ₂ ^ (3 : ℕ)))
  have hcoeff_nonneg : 0 ≤ coeff := by
    positivity
  have hpow :
      ‖x (N + 1) - xStar‖ ^ (8 : ℕ) ≤ (3 * (R : ℝ) / (N : ℝ)) ^ (8 : ℕ) :=
    pow_le_pow_left₀ (norm_nonneg _) hdistance_decay _
  calc
    f (x (N + 1)) - f xStar ≤
        coeff *
          ‖x (N + 1) - xStar‖ ^ (8 : ℕ) :=
      hgap_upper
    _ ≤
        coeff *
          (3 * (R : ℝ) / (N : ℝ)) ^ (8 : ℕ) := by
      exact mul_le_mul_of_nonneg_left hpow hcoeff_nonneg
    _ = (((3 : ℝ) ^ (17 : ℕ)) * (L3 : ℝ) ^ (4 : ℕ) * (R : ℝ) ^ (8 : ℕ)) /
          (2 * σ₂ ^ (3 : ℕ) * (N : ℝ) ^ (8 : ℕ)) := by
      dsimp [coeff]
      rw [div_pow, mul_pow]
      field_simp [hN_ne, ne_of_gt hσ₂]

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith

/-!
# Leftward secant extrapolation for convex functions

A convex function on a subset of a linearly ordered field lies above
the extrapolation of a secant to the left of its endpoints, provided
the outer points belong to the convex set. If the function is positive
at the middle point and nonpositive at the right endpoint, the
extrapolated lower bound at the left point depends only on the
middle value and the ratio of the two interval lengths. The module
also gives this bound for parameterized real-valued slices on a
closed left ray.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapters 2 and 3.
-/

public section

namespace ConvexOn

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable {s : Set 𝕜} {f : 𝕜 → 𝕜}

/-- For a convex function on a subset of a linearly ordered field, the secant through
`t₁ < t₂` gives a lower bound at `t₁ - Δ` when `Δ ≥ 0` and both outer endpoints belong
to the subset. For a positive shift this follows by comparing the adjacent secants
over `[t₁ - Δ, t₁]` and `[t₁, t₂]`. At zero shift the bound is an equality. -/
theorem secant_lower_bound_left_shift (hf : ConvexOn 𝕜 s f)
    {t1 t2 Delta : 𝕜} (hleft : t1 - Delta ∈ s) (ht2 : t2 ∈ s)
    (hDelta : 0 ≤ Delta) (ht : t1 < t2) :
    f (t1 - Delta) ≥
      f t1 + (Delta / (t2 - t1)) * (f t1 - f t2) := by
  rcases eq_or_lt_of_le hDelta with rfl | hDelta
  · simp
  have hleft_lt : t1 - Delta < t1 := sub_lt_self _ hDelta
  have hwidth : t1 - (t1 - Delta) = Delta := by ring
  have hslope :
      (f t1 - f (t1 - Delta)) / Delta ≤ (f t2 - f t1) / (t2 - t1) := by
    simpa only [hwidth] using hf.slope_mono_adjacent hleft ht2 hleft_lt ht
  have hstep :
      f t1 - f (t1 - Delta) ≤
        ((f t2 - f t1) / (t2 - t1)) * Delta := by
    exact (div_le_iff₀ hDelta).1 hslope
  have hbound :
      f t1 - f (t1 - Delta) ≤
        (Delta / (t2 - t1)) * (f t2 - f t1) := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hstep
  linarith

/-- Let `f` be convex on a subset of a linearly ordered field, with `t₀` and `t₂` in that
subset and `t₀ < t₁ ≤ t₂`. If `f t₁` is positive and `f t₂` is nonpositive, then
`t₁ < t₂` and extrapolating the secant gives a lower bound for `f t₀` in terms of
`f t₁` and the ratio `(t₁ - t₀) / (t₂ - t₁)`. -/
theorem strict_lt_and_secant_lower_bound_of_nonpos_right
    (hf : ConvexOn 𝕜 s f) {t0 t1 t2 : 𝕜} (ht0 : t0 ∈ s) (ht2 : t2 ∈ s)
    (ht0t1 : t0 < t1) (ht1t2 : t1 ≤ t2)
    (hpos : 0 < f t1) (ht2_nonpos : f t2 ≤ 0) :
    t1 < t2 ∧
      f t0 ≥ f t1 + ((t1 - t0) / (t2 - t1)) * f t1 := by
  have ht1_ne_t2 : t1 ≠ t2 := by
    intro h
    exact not_le_of_gt hpos (by simpa [h] using ht2_nonpos)
  have ht1t2' : t1 < t2 :=
    lt_of_le_of_ne ht1t2 ht1_ne_t2
  let coeff : 𝕜 := (t1 - t0) / (t2 - t1)
  have hcoeff_nonneg : 0 ≤ coeff := by
    dsimp [coeff]
    exact div_nonneg (sub_nonneg.mpr ht0t1.le) (sub_nonneg.mpr ht1t2'.le)
  have hshift : t1 - (t1 - t0) = t0 := by
    ring
  have hleft : t1 - (t1 - t0) ∈ s := by
    simpa [hshift] using ht0
  have hsecant :
      f t1 + coeff * (f t1 - f t2) ≤ f t0 := by
    dsimp [coeff]
    simpa [hshift] using
      (hf.secant_lower_bound_left_shift
        hleft
        ht2
        (sub_nonneg.mpr ht0t1.le)
        ht1t2')
  have hdrop_term :
      coeff * f t1 ≤ coeff * (f t1 - f t2) := by
    refine mul_le_mul_of_nonneg_left ?_ hcoeff_nonneg
    linarith
  have hdrop :
      f t1 + coeff * f t1 ≤
        f t1 + coeff * (f t1 - f t2) := by
    simpa [add_assoc, add_left_comm, add_comm] using
      add_le_add_left hdrop_term (f t1)
  refine ⟨ht1t2', ?_⟩
  simpa [coeff] using hdrop.trans hsecant

end ConvexOn

universe u v

/-- Let `f = estimatedValue k X` be a real-valued slice that is convex on `Set.Iic τ`.
If `t0 < t1 ≤ τ`, `f t1` is positive and `f τ` is nonpositive, then `t1 < τ`
and secant extrapolation gives the lower bound
`f t1 + ((t1 - t0) / (τ - t1)) * f t1` for `f t0`. -/
theorem estimatedValue_strict_lt_right_and_secant_lower_bound_of_nonpos_right
    {Index : Type u} {Param : Type v}
    (estimatedValue : Index → Param → ℝ → ℝ) (k : Index) (X : Param)
    {t0 t1 τ : ℝ}
    (ht01 : t0 < t1)
    (ht1_le_right : t1 ≤ τ)
    (hpositive : 0 < estimatedValue k X t1)
    (hright_nonpos : estimatedValue k X τ ≤ 0)
    (hconvex : ConvexOn ℝ (Set.Iic τ) (estimatedValue k X)) :
    t1 < τ ∧
      estimatedValue k X t0 ≥
        estimatedValue k X t1 + ((t1 - t0) / (τ - t1)) * estimatedValue k X t1 := by
  have ht0_mem : t0 ∈ Set.Iic τ := ht01.le.trans ht1_le_right
  exact hconvex.strict_lt_and_secant_lower_bound_of_nonpos_right
    ht0_mem (le_rfl : τ ≤ τ) ht01 ht1_le_right hpositive hright_nonpos

/-- Let `f = estimatedValue k X` be a real-valued slice that is convex on `Set.Iic τ`.
If `t0 < t1 ≤ τ`, `f t1` is positive and `f τ = 0`, then `t1 < τ`
and the secant through `t1` and `τ` gives the lower bound
`f t1 + ((t1 - t0) / (τ - t1)) * f t1` for `f t0`. -/
theorem ConvexOn.strict_lt_and_secant_lower_bound_of_eq_zero_on_Iic
    {Index : Type u} {Param : Type v}
    (estimatedValue : Index → Param → ℝ → ℝ) (k : Index) (X : Param)
    {t0 t1 τ : ℝ}
    (ht01 : t0 < t1)
    (ht1_le_right : t1 ≤ τ)
    (hpositive : 0 < estimatedValue k X t1)
    (hright_zero : estimatedValue k X τ = 0)
    (hconvex : ConvexOn ℝ (Set.Iic τ) (estimatedValue k X)) :
    τ > t1 ∧
      estimatedValue k X t0 ≥
        estimatedValue k X t1 + ((t1 - t0) / (τ - t1)) * estimatedValue k X t1 := by
  exact estimatedValue_strict_lt_right_and_secant_lower_bound_of_nonpos_right
    estimatedValue k X ht01 ht1_le_right hpositive (le_of_eq hright_zero) hconvex

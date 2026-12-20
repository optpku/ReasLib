/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Geometric
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.MeasureTheory.Measure.Real
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# The CDF of a scaled geometric law

For success probability `p > 0`, the geometric law puts mass
`1 - (1 - p)^m` on the first `m` nonnegative integers. Under the scaling
`k ↦ k / a` with `a > 0`, the CDF vanishes below zero. At a nonnegative
threshold `x`, it equals `1 - (1 - p)^(⌊a * x⌋ + 1)`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 13.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- For a nonzero success probability `p`, the geometric law assigns real mass
`1 - (1 - p)^m` to the initial segment `{0, ..., m - 1}`. -/
theorem geometricMeasure_real_range (p : unitInterval) (hp : p ≠ 0) (m : ℕ) :
    (geometricMeasure p).real (Finset.range m : Set ℕ) = 1 - (1 - (p : ℝ)) ^ m := by
  -- Sum the singleton masses and apply the finite geometric series identity.
  rw [← sum_measureReal_singleton (Finset.range m)]
  simp only [geometricMeasure_real_singleton hp, ← Finset.sum_mul]
  simpa only [sub_sub_cancel] using geom_sum_mul_neg (1 - (p : ℝ)) m

/-- Dividing natural numbers by a positive scale gives an empty preimage of `Iic x` for
negative `x`, since all scaled values are nonnegative. -/
private lemma scaledNatDiv_preimage_Iic_of_neg (a : ℝ) (ha : 0 < a) {x : ℝ} (hx : x < 0) :
    (fun k : ℕ ↦ (k : ℝ) / a) ⁻¹' Set.Iic x = (∅ : Set ℕ) := by
  ext k
  constructor
  · intro hk
    have hk_le : (k : ℝ) / a ≤ x := hk
    exact (hx.not_ge ((div_nonneg (Nat.cast_nonneg k) ha.le).trans hk_le)).elim
  · intro hk
    simp at hk

/-- For `x ≥ 0`, dividing natural numbers by a positive scale `a` pulls `Iic x` back
to the initial segment `{0, ..., ⌊a * x⌋}`. -/
private lemma scaledNatDiv_preimage_Iic_of_nonneg (a : ℝ) (ha : 0 < a) {x : ℝ} (hx : 0 ≤ x) :
    (fun k : ℕ ↦ (k : ℝ) / a) ⁻¹' Set.Iic x =
      (Finset.range (Nat.floor (a * x) + 1) : Set ℕ) := by
  ext k
  -- Convert the division inequality into a bound on the natural number, then take the floor.
  change (k : ℝ) / a ≤ x ↔ k ∈ Finset.range (Nat.floor (a * x) + 1)
  rw [div_le_iff₀ ha, Finset.mem_range, Nat.lt_succ_iff, mul_comm x a,
    Nat.le_floor_iff (mul_nonneg ha.le hx)]

/-- The cumulative distribution function of a geometric law with nonzero success probability
`p`, pushed forward along `k ↦ k / a` for `a > 0`, is zero below zero. At a nonnegative
threshold `x` it equals `1 - (1 - p)^(⌊a * x⌋ + 1)`. -/
theorem cdf_geometricMeasure_map_div (p : unitInterval) (hp : p ≠ 0) (a : ℝ) (ha : 0 < a)
    (x : ℝ) :
    cdf ((geometricMeasure p).map (fun k : ℕ ↦ (k : ℝ) / a)) x =
      if x < 0 then 0 else 1 - (1 - (p : ℝ)) ^ (Nat.floor (a * x) + 1) := by
  have hmeas : Measurable (fun k : ℕ ↦ (k : ℝ) / a) := measurable_of_countable _
  -- Express the CDF as the real mass of the preimage of the closed lower interval.
  rw [@cdf_eq_real _ (Measure.isProbabilityMeasure_map hmeas.aemeasurable) x,
    map_measureReal_apply hmeas measurableSet_Iic]
  by_cases hx : x < 0
  · rw [ite_eq_left hx, scaledNatDiv_preimage_Iic_of_neg a ha hx]
    simp
  · rw [ite_eq_right hx, scaledNatDiv_preimage_Iic_of_nonneg a ha (le_of_not_gt hx)]
    exact geometricMeasure_real_range p hp _

end ProbabilityTheory

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Lower semicontinuity of the Hamming count

The function `l0Indicator` is zero at the origin and one elsewhere. Its sublevel sets are
empty, the singleton origin, or all of the real line, so it is lower semicontinuous.
On a finite real coordinate space, the Hamming count is the sum of these indicators over
the coordinates. This gives lower semicontinuity of the real-valued count in the product
topology.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 2.
-/

@[expose] public section

open scoped BigOperators

universe u

/-- The scalar `{0, 1}`-valued indicator of the nonzero locus, expressed via the canonical set
indicator. -/
noncomputable def l0Indicator (y : ℝ) : ℝ :=
  ({0} : Set ℝ)ᶜ.indicator (fun _ ↦ (1 : ℝ)) y

/-- `l0Indicator` is the canonical set indicator of the complement of `{0}` with constant value
`1`. -/
theorem l0Indicator_eq_indicator_compl :
    l0Indicator = (({0} : Set ℝ)ᶜ.indicator fun _ ↦ (1 : ℝ)) :=
  rfl

/-- The scalar `ℓ₀` indicator vanishes at the origin. -/
@[simp] theorem l0Indicator_zero :
    l0Indicator 0 = 0 := by
  simp [l0Indicator]

/-- Away from the origin, the scalar `ℓ₀` indicator is `1`. -/
@[simp] theorem l0Indicator_of_ne_zero {y : ℝ} (hy : y ≠ 0) :
    l0Indicator y = 1 := by
  simp [l0Indicator, hy]

/-- The scalar `ℓ₀` indicator vanishes exactly at the origin. -/
@[simp] theorem l0Indicator_eq_zero_iff {y : ℝ} :
    l0Indicator y = 0 ↔ y = 0 := by
  by_cases hy : y = 0
  · simp [hy]
  · simp [hy]

/-- The scalar `ℓ₀` indicator equals `1` exactly away from the origin. -/
@[simp] theorem l0Indicator_eq_one_iff {y : ℝ} :
    l0Indicator y = 1 ↔ y ≠ 0 := by
  by_cases hy : y = 0
  · simp [hy]
  · simp [hy]

section

/-- The sublevel set of `l0Indicator` is empty below `0`. -/
theorem l0Indicator_sublevelSet_of_lt_zero {a : ℝ} (ha : a < 0) :
    l0Indicator ⁻¹' Set.Iic a = ∅ := by
  ext y
  by_cases hy : y = 0
  · simp [l0Indicator, hy, not_le.mpr ha]
  · have h1 : ¬ (1 : ℝ) ≤ a := not_le.mpr (lt_trans ha zero_lt_one)
    simp [l0Indicator, hy, h1]

/-- Between `0` and `1`, the sublevel set of `l0Indicator` is the singleton `{0}`. -/
theorem l0Indicator_sublevelSet_of_nonneg_of_lt_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    l0Indicator ⁻¹' Set.Iic a = ({0} : Set ℝ) := by
  ext y
  by_cases hy : y = 0
  · simp [hy, ha0]
  · have h1 : ¬ (1 : ℝ) ≤ a := not_le.mpr ha1
    simp [hy, h1]

/-- Once the level is at least `1`, the sublevel set of `l0Indicator` is all of `ℝ`. -/
theorem l0Indicator_sublevelSet_of_one_le {a : ℝ} (ha : 1 ≤ a) :
    l0Indicator ⁻¹' Set.Iic a = Set.univ := by
  ext y
  have h0 : 0 ≤ a := le_trans zero_le_one ha
  by_cases hy : y = 0
  · simp [hy, h0]
  · simp [hy, ha]

/-- Every real sublevel set of `l0Indicator` is closed. -/
theorem l0Indicator_isClosed_preimage_Iic (a : ℝ) :
    IsClosed (l0Indicator ⁻¹' Set.Iic a) := by
  by_cases ha0 : a < 0
  · simp [l0Indicator_sublevelSet_of_lt_zero ha0]
  · by_cases ha1 : a < 1
    · have h0a : 0 ≤ a := le_of_not_gt ha0
      simp [l0Indicator_sublevelSet_of_nonneg_of_lt_one h0a ha1]
    · have h1a : 1 ≤ a := le_of_not_gt ha1
      simp [l0Indicator_sublevelSet_of_one_le h1a]

/-- The scalar nonzero indicator is lower semicontinuous on `ℝ`. -/
theorem l0Indicator_lowerSemicontinuous :
    LowerSemicontinuous l0Indicator := by
  exact lowerSemicontinuous_iff_isClosed_preimage.2 l0Indicator_isClosed_preimage_Iic

section

variable {ι : Type u} [Fintype ι]

/-- The `ℓ₀` count is the finite sum of the scalar nonzero indicators of the coordinates. -/
theorem hammingNorm_eq_sum_l0Indicator (x : ι → ℝ) :
    (hammingNorm x : ℝ) = ∑ i, l0Indicator (x i) := by
  classical
  rw [hammingNorm]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : x i = 0
  · simp [l0Indicator, hi]
  · simp [l0Indicator, hi]

/-- The real-valued Hamming count on a finite real coordinate space is lower semicontinuous
in the product topology. -/
theorem hammingNorm_lowerSemicontinuous :
    LowerSemicontinuous (fun x : ι → ℝ ↦ (hammingNorm x : ℝ)) := by
  have hcoord : ∀ i, LowerSemicontinuous (fun x : ι → ℝ ↦ l0Indicator (x i)) := by
    intro i
    simpa [Function.comp] using! l0Indicator_lowerSemicontinuous.comp (continuous_apply i)
  have hsum : LowerSemicontinuous (fun x : ι → ℝ ↦ ∑ i, l0Indicator (x i)) :=
    lowerSemicontinuous_sum fun i _ ↦ hcoord i
  simpa [hammingNorm_eq_sum_l0Indicator] using hsum

end

end

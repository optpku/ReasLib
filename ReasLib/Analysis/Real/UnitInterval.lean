/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Ziyu Wang, Zaiwen Wen, Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.UnitInterval
public import ReasLib.Analysis.MetricSpace.Axioms
public import Mathlib.Tactic.NormNum

/-!
# Points and an endpoint swap on the real unit interval

The endpoint swap exchanges zero and one and fixes the interior of the closed
unit interval. It is a bijective involution, and pulling back the usual
distance along it gives a metric.

The module also records unit-interval membership for reciprocals of positive
natural numbers and provides the points one half and two thirds. For a
parameter in the unit interval, its nonnegative real weight is positive away
from zero and the complementary weight is positive away from one.

## References

* Terence Tao, *Analysis II*, Section 1.1.
* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 2.
-/

@[expose] public section

/-- The reciprocal of a nonzero natural number belongs to the closed real unit interval. -/
lemma one_div_mem_Icc_zero_one_of_nat_pos (n : ℕ) (hn : n ≠ 0) :
    ((1 : ℝ) / (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos_nat : 0 < n := Nat.pos_of_ne_zero hn
  have hpos_real : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast hpos_nat
  have hle_nat : (1 : ℕ) ≤ n := Nat.succ_le_iff.mpr hpos_nat
  have hle_real : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hle_nat
  have hnonneg : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by
    exact one_div_nonneg.mpr (le_of_lt hpos_real)
  have hle_one : (1 : ℝ) / (n : ℝ) ≤ (1 : ℝ) := by
    exact (div_le_one hpos_real).2 hle_real
  exact ⟨hnonneg, hle_one⟩

/-- Zero and one belong to the closed real unit interval. -/
lemma zero_mem_Icc_zero_one_and_one_mem_Icc_zero_one :
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨unitInterval.zero_mem, unitInterval.one_mem⟩

/-- The endpoint swap on the closed real unit interval sends zero to one and one to zero, and fixes every other point. -/
noncomputable def swapEndpointsOnUnitInterval :
    {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1} → {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1} :=
  fun x =>
    if _ : (x : ℝ) = 0 then
      ⟨1, (zero_mem_Icc_zero_one_and_one_mem_Icc_zero_one).2⟩
    else if _ : (x : ℝ) = 1 then
      ⟨0, (zero_mem_Icc_zero_one_and_one_mem_Icc_zero_one).1⟩
    else
      x

/-- The distance between two points is the absolute difference of their images under the endpoint swap. -/
noncomputable def swapEndpointsMetric
    (x y : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1}) : ℝ :=
  |(swapEndpointsOnUnitInterval x : ℝ) - (swapEndpointsOnUnitInterval y : ℝ)|

/-- The endpoint swap has its explicit conditional formula. -/
lemma swapEndpointsOnUnitInterval_apply (x : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1}) :
    swapEndpointsOnUnitInterval x =
      if _ : (x : ℝ) = 0 then
        ⟨1, (zero_mem_Icc_zero_one_and_one_mem_Icc_zero_one).2⟩
      else if _ : (x : ℝ) = 1 then
        ⟨0, (zero_mem_Icc_zero_one_and_one_mem_Icc_zero_one).1⟩
      else x := rfl

/-- The endpoint swap sends zero to one. -/
lemma swapEndpointsOnUnitInterval_zero : swapEndpointsOnUnitInterval 0 = 1 := by
  simp [swapEndpointsOnUnitInterval]

/-- The endpoint swap sends one to zero. -/
lemma swapEndpointsOnUnitInterval_one : swapEndpointsOnUnitInterval 1 = 0 := by
  simp [swapEndpointsOnUnitInterval]

/-- A point with real value different from both endpoints is fixed by the endpoint swap. -/
lemma swapEndpointsOnUnitInterval_of_ne
    (x : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1})
    (h0 : (x : ℝ) ≠ 0) (h1 : (x : ℝ) ≠ 1) :
    swapEndpointsOnUnitInterval x = x := by
  simp [swapEndpointsOnUnitInterval, h0, h1]

/-- Applying the endpoint swap twice returns the original point. -/
lemma swapEndpointsOnUnitInterval_involutive :
    Function.Involutive swapEndpointsOnUnitInterval := by
  intro x
  by_cases h0 : (x : ℝ) = 0
  · have hx : x = 0 := Subtype.ext h0
    rw [hx, swapEndpointsOnUnitInterval_zero, swapEndpointsOnUnitInterval_one]
  · by_cases h1 : (x : ℝ) = 1
    · have hx : x = 1 := Subtype.ext h1
      rw [hx, swapEndpointsOnUnitInterval_one, swapEndpointsOnUnitInterval_zero]
    · rw [swapEndpointsOnUnitInterval_of_ne x h0 h1,
        swapEndpointsOnUnitInterval_of_ne x h0 h1]

/-- The endpoint swap is a bijection of the closed real unit interval. -/
lemma swapEndpointsOnUnitInterval_bijective :
    Function.Bijective swapEndpointsOnUnitInterval :=
  swapEndpointsOnUnitInterval_involutive.bijective

/-- The distance pulled back by the endpoint swap is the absolute difference of image values. -/
lemma swapEndpointsMetric_apply (x y : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1}) :
    swapEndpointsMetric x y =
      |(swapEndpointsOnUnitInterval x : ℝ) - (swapEndpointsOnUnitInterval y : ℝ)| := rfl

/-- The distance pulled back by the endpoint swap satisfies the four metric laws. -/
lemma swapEndpointsMetric_metricAxioms : MetricAxioms swapEndpointsMetric := by
  exact MetricAxioms.dist.comap
    (fun x => (swapEndpointsOnUnitInterval x : ℝ))
    (Subtype.val_injective.comp swapEndpointsOnUnitInterval_bijective.injective)

open scoped unitInterval
open unitInterval

/-- The real number `2 / 3` belongs to the closed unit interval. -/
theorem twoThirds_mem_unitInterval : ((2 : ℝ) / 3) ∈ I := by
  norm_num

/-- The point `2 / 3` in the closed real unit interval. -/
noncomputable def twoThirdsUnitInterval : unitInterval :=
  ⟨(2 : ℝ) / 3, twoThirds_mem_unitInterval⟩

/-- The real number `1 / 2` belongs to the closed unit interval. -/
theorem oneHalf_mem_unitInterval : ((1 : ℝ) / 2) ∈ I := by
  norm_num

/-- The midpoint coefficient `1 / 2` in the closed real unit interval. -/
noncomputable def oneHalfUnitInterval : unitInterval :=
  ⟨(1 : ℝ) / 2, oneHalf_mem_unitInterval⟩

namespace unitInterval

/-- The nonnegative real weight of a unit interval parameter is positive away from zero. -/
lemma toNNReal_pos_of_ne_zero (p : unitInterval) (hp0 : p ≠ 0) :
    0 < toNNReal p := by
  apply NNReal.coe_pos.mp
  rw [coe_toNNReal]
  change (0 : unitInterval) < p
  exact unitInterval.pos_iff_ne_zero.mpr hp0

/-- The nonnegative real weight of the complementary parameter `1 - p` is positive away
from `p = 1`. -/
lemma toNNReal_symm_pos_of_ne_one (p : unitInterval) (hp1 : p ≠ 1) :
    0 < toNNReal (σ p) :=
  toNNReal_pos_of_ne_zero (σ p) (fun h ↦ hp1 (symm_eq_zero.mp h))

end unitInterval

end

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.UnitInterval
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Geometrically weighted counting measure

`MeasureTheory.Measure.geometricCount` weights counting measure on `ℤ` by
`(r / (1 - r)) ^ x` at each integer `x`, with the real weight interpreted in
`ℝ≥0∞`. For `0 < r < 1`, the weighted measure equals counting measure exactly
when `r = 1 / 2`. Evaluating the mass of `{1}` determines this parameter.
-/

public section

open scoped unitInterval

namespace MeasureTheory.Measure

/-- Counting measure on `ℤ` weighted by the geometric density
`x ↦ ENNReal.ofReal ((r / (1 - r)) ^ x)` for a parameter `r` in the closed unit interval. -/
@[expose] noncomputable def geometricCount (r : I) : Measure ℤ :=
  Measure.count.withDensity
    (fun x : ℤ ↦ ENNReal.ofReal (((r : ℝ) / (1 - (r : ℝ))) ^ x))

/-- The geometrically weighted counting measure assigns the weight
`ENNReal.ofReal ((r / (1 - r)) ^ x)` to the singleton `{x}`. -/
theorem geometricCount_apply_singleton (r : I) (x : ℤ) :
    geometricCount r {x} = ENNReal.ofReal (((r : ℝ) / (1 - (r : ℝ))) ^ x) := by
  rw [geometricCount, withDensity_apply _ (measurableSet_singleton x),
    lintegral_singleton, count_singleton, mul_one]

/-- At `r = 1 / 2`, the geometric density on the integers is constantly one. -/
private lemma geometricCount_density_eq_one_of_eq_half {r : I} (hr : (r : ℝ) = 1 / 2) :
    (fun x : ℤ ↦ ENNReal.ofReal (((r : ℝ) / (1 - (r : ℝ))) ^ x)) = 1 := by
  funext x
  rw [hr]
  have hratio : ((1 : ℝ) / 2) / (1 - (1 : ℝ) / 2) = 1 := by
    norm_num
  rw [hratio]
  simp

/-- At `r = 1 / 2`, the geometric weights are all one, so the weighted measure equals
counting measure on `ℤ`. -/
lemma geometricCount_eq_count_of_eq_half {r : I} (hr : (r : ℝ) = 1 / 2) :
    geometricCount r = (Measure.count : Measure ℤ) := by
  rw [geometricCount, geometricCount_density_eq_one_of_eq_half hr]
  exact withDensity_one (μ := (Measure.count : Measure ℤ))

/-- For `0 < r < 1` and `r ≠ 1 / 2`, the geometrically weighted measure and counting
measure on `ℤ` give different masses to `{1}`, so the measures are distinct. -/
theorem geometricCount_ne_count
    (r : I) (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) (hrne : (r : ℝ) ≠ 1 / 2) :
    geometricCount r ≠ (Measure.count : Measure ℤ) := by
  intro hμ
  have hone := congrArg (fun μ : Measure ℤ ↦ μ ({1} : Set ℤ)) hμ
  change geometricCount r ({1} : Set ℤ) = (Measure.count : Measure ℤ) {1} at hone
  rw [geometricCount_apply_singleton] at hone
  have hden_pos : 0 < 1 - (r : ℝ) := sub_pos.mpr hr1
  have hratio_nonneg : 0 ≤ (r : ℝ) / (1 - (r : ℝ)) :=
    div_nonneg hr0.le hden_pos.le
  have hone_ratio : (r : ℝ) / (1 - (r : ℝ)) = 1 := by
    simpa only [zpow_one, count_singleton, ENNReal.toReal_ofReal hratio_nonneg,
      ENNReal.toReal_one] using congrArg ENNReal.toReal hone
  have hr_half : (r : ℝ) = 1 / 2 := by
    have hcross := (div_eq_iff hden_pos.ne').mp hone_ratio
    linarith
  exact hrne hr_half

/-- For `0 < r < 1`, the geometrically weighted counting measure on `ℤ` differs from
counting measure exactly when `r ≠ 1 / 2`. -/
theorem geometricCount_ne_count_iff
    (r : I) (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) :
    geometricCount r ≠ (Measure.count : Measure ℤ) ↔ (r : ℝ) ≠ 1 / 2 := by
  constructor
  · intro hne hr
    exact hne (geometricCount_eq_count_of_eq_half hr)
  · intro hrne
    exact geometricCount_ne_count r hr0 hr1 hrne

end MeasureTheory.Measure

/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Null horizontal slices for planar Lebesgue measure

Every set of the form `s × {0}` in `ℝ × ℝ` has Lebesgue outer measure zero,
since planar Lebesgue measure is a product and the singleton factor has measure
zero. This applies to the horizontal unit segment and the full horizontal axis.
-/

public section

namespace MeasureTheory

/-- The horizontal unit segment is the product of the closed unit interval and the singleton zero. -/
private lemma horizontalSegment_eq_prod :
    ((fun x : ℝ => (x, (0 : ℝ))) '' Set.Icc (0 : ℝ) 1) =
      Set.Icc (0 : ℝ) 1 ×ˢ ({(0 : ℝ)} : Set ℝ) := by
  ext p
  rcases p with ⟨x, y⟩
  simp [Set.mem_prod, eq_comm]

/-- The horizontal axis is the product of the real line and the singleton zero. -/
private lemma horizontalAxis_eq_prod :
    Set.range (fun x : ℝ => (x, (0 : ℝ))) =
      Set.univ ×ˢ ({(0 : ℝ)} : Set ℝ) := by
  ext p
  rcases p with ⟨x, y⟩
  simp [Set.mem_prod, eq_comm]

/-- Every horizontal slice `s ×ˢ {0}` has Lebesgue outer measure zero. -/
lemma volume_prod_singleton_zero (s : Set ℝ) :
    ((MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).toOuterMeasure)
      (s ×ˢ ({(0 : ℝ)} : Set ℝ)) = 0 := by
  rw [MeasureTheory.Measure.toOuterMeasure_apply]
  rw [MeasureTheory.Measure.volume_eq_prod]
  rw [MeasureTheory.Measure.prod_prod]
  rw [Real.volume_singleton, mul_zero]

/-- The horizontal unit segment and the full horizontal axis in the real plane both have
Lebesgue outer measure zero. -/
theorem volume_horizontalAxis :
    ((MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).toOuterMeasure)
        ((fun x : ℝ => (x, (0 : ℝ))) '' Set.Icc (0 : ℝ) 1) = 0 ∧
      ((MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).toOuterMeasure)
        (Set.range (fun x : ℝ => (x, (0 : ℝ)))) = 0 := by
  constructor
  · rw [horizontalSegment_eq_prod]
    exact volume_prod_singleton_zero (Set.Icc (0 : ℝ) 1)
  · rw [horizontalAxis_eq_prod]
    exact volume_prod_singleton_zero Set.univ

end MeasureTheory

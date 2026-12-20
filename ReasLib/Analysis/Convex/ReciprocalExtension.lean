/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.HyperbolicRegion
public import ReasLib.Analysis.Convex.WithTopFunction
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# The extended reciprocal on the positive real line

The extension has value `1 / x` for positive `x` and positive infinity
elsewhere, so its effective domain is the open positive ray. Its effective
epigraph is the region with `x > 0` and `y ≥ 1 / x`. For a positive
threshold `r`, the strict superlevel set is the open ray to the left of
`1 / r`, while nonpositive thresholds give the whole line. These open sets
establish lower semicontinuity.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic
  Course* (2004), Chapter 3.
-/

public section

namespace WithTopConvexAnalysis

open scoped WithTopConvexAnalysis
open ReasLib.Analysis.Convex (reciprocalEpigraph mem_reciprocalEpigraph_iff)

/-- The reciprocal function on `(0, ∞)` extended by `⊤` on the nonpositive reals. -/
noncomputable def positiveReciprocalExtension : ℝ → WithTop ℝ :=
  fenchelPrimalExtension (Set.Ioi (0 : ℝ)) (fun x : ℝ => 1 / x)

/-- At a positive real `x`, the extended reciprocal takes the finite value `1 / x`.
At every other point it takes the value `⊤`. -/
theorem positiveReciprocalExtension_apply (x : ℝ) :
    positiveReciprocalExtension x = if 0 < x then ((1 / x : ℝ) : WithTop ℝ) else ⊤ := by
  unfold positiveReciprocalExtension
  by_cases hx : 0 < x
  · rw [ite_eq_left hx]
    exact fenchelPrimalExtension_apply_of_mem (show x ∈ Set.Ioi (0 : ℝ) from hx)
  · rw [ite_eq_right hx]
    exact fenchelPrimalExtension_apply_of_not_mem (show x ∉ Set.Ioi (0 : ℝ) from hx)

/-- A real point belongs to the effective domain of the extended reciprocal exactly when it is
positive. -/
theorem mem_dom_positiveReciprocalExtension_iff (x : ℝ) :
    x ∈ dom positiveReciprocalExtension ↔ 0 < x :=
  mem_dom_fenchelPrimalExtension_iff (Q := Set.Ioi (0 : ℝ)) (f := fun x => 1 / x)

/-- The effective domain of the extended reciprocal is the open positive ray. -/
theorem dom_positiveReciprocalExtension :
    dom positiveReciprocalExtension = Set.Ioi (0 : ℝ) :=
  dom_fenchelPrimalExtension

/-- The effective domain of the extended reciprocal is open in `ℝ`. -/
theorem isOpen_dom_positiveReciprocalExtension : IsOpen (dom positiveReciprocalExtension) := by
  rw [dom_positiveReciprocalExtension]
  exact isOpen_Ioi

/-- The effective epigraph of the extended reciprocal consists of the real pairs with positive
first coordinate and second coordinate at least the reciprocal of the first. -/
theorem effectiveEpigraph_positiveReciprocalExtension :
    effectiveEpigraph positiveReciprocalExtension = reciprocalEpigraph := by
  ext p
  rw [mem_effectiveEpigraph_iff, mem_dom_positiveReciprocalExtension_iff,
    mem_reciprocalEpigraph_iff, positiveReciprocalExtension_apply]
  by_cases hp : 0 < p.1 <;> simp [hp]

/-- The strict superlevel set of the extended reciprocal at a finite threshold `r` is all of
`ℝ` if `r ≤ 0`, and the open left ray ending at `1 / r` if `r > 0`. -/
theorem positiveReciprocalExtension_preimage_Ioi_coe (r : ℝ) :
    positiveReciprocalExtension ⁻¹' Set.Ioi (r : WithTop ℝ) =
      if r ≤ 0 then Set.univ else Set.Iio (1 / r) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Ioi, positiveReciprocalExtension_apply]
  by_cases hr : r ≤ 0
  · by_cases hx : 0 < x
    · have hxr : r < 1 / x := lt_of_le_of_lt hr (one_div_pos.mpr hx)
      simpa [hr, hx, one_div] using hxr
    · simp [hr, hx]
  · have hr0 : 0 < r := lt_of_not_ge hr
    by_cases hx : 0 < x
    · simpa [hr, hx] using lt_one_div hr0 hx
    · have hx_lt : x < 1 / r := lt_of_le_of_lt (le_of_not_gt hx) (one_div_pos.mpr hr0)
      simpa [hr, hx, one_div] using hx_lt

/-- The extended reciprocal on the real line is lower semicontinuous. -/
theorem lowerSemicontinuous_positiveReciprocalExtension :
    LowerSemicontinuous positiveReciprocalExtension := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  cases y using WithTop.recTopCoe with
  | top => simp
  | coe r =>
    rw [positiveReciprocalExtension_preimage_Ioi_coe]
    by_cases hr : r ≤ 0
    · simpa only [ite_eq_left hr] using (isOpen_univ : IsOpen (Set.univ : Set ℝ))
    · simpa only [ite_eq_right hr] using (isOpen_Iio : IsOpen (Set.Iio (1 / r)))

end WithTopConvexAnalysis

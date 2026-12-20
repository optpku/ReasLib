/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Pushforward under integer addition

For a measure on `ℤ × ℤ`, the mass assigned to `{x}` by the pushforward under
addition is the sum of the masses at `(x - y, y)` over `y : ℤ`. These points
are the disjoint singleton pieces of the fiber over `x`.
-/

public section

open scoped BigOperators

namespace MeasureTheory.Measure

/-- For a measure `μ` on the integer lattice, the pushforward under addition assigns to
`{x}` the sum of the masses of the points `(x - y, y)` over all integers `y`. -/
theorem map_add_int_apply_singleton (μ : Measure (ℤ × ℤ)) (x : ℤ) :
    μ.map (fun p : ℤ × ℤ ↦ p.1 + p.2) ({x} : Set ℤ) =
      ∑' y : ℤ, μ ({(x - y, y)} : Set (ℤ × ℤ)) := by
  have hAdd : Measurable (fun p : ℤ × ℤ ↦ p.1 + p.2) := measurable_of_countable _
  -- The fiber over x is the disjoint union of its singleton points.
  have hpre : (fun p : ℤ × ℤ ↦ p.1 + p.2) ⁻¹' ({x} : Set ℤ) =
      ⋃ y : ℤ, ({(x - y, y)} : Set (ℤ × ℤ)) := by
    ext p
    constructor
    · intro hp
      have hsum := Set.mem_singleton_iff.mp (Set.mem_preimage.mp hp)
      exact Set.mem_iUnion.mpr
        ⟨p.2, Set.mem_singleton_iff.mpr (Prod.ext (eq_sub_iff_add_eq.mpr hsum) rfl)⟩
    · intro hp
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hp
      have hpoint := Set.mem_singleton_iff.mp hy
      exact Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (by
        rw [hpoint]
        exact sub_add_cancel x y))
  rw [Measure.map_apply hAdd (measurableSet_singleton x), hpre]
  refine measure_iUnion ?_ (fun y ↦ measurableSet_singleton (x - y, y))
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro p hi hj
  have hpair := (Set.mem_singleton_iff.mp hi).symm.trans (Set.mem_singleton_iff.mp hj)
  exact hij (congrArg Prod.snd hpair)

end MeasureTheory.Measure

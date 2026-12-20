/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Sub-probability measures

The predicate `IsSubProbabilityMeasure` characterizes measures of total mass at
most one. This bound gives an instance of `IsFiniteMeasure` for every
sub-probability measure.
-/

public section

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- A sub-probability measure is a measure with total mass at most `1`. -/
class IsSubProbabilityMeasure (μ : Measure α) : Prop where
  measure_univ_le_one : μ Set.univ ≤ 1

/-- A measure is sub-probability exactly when its total mass is at most `1`. -/
theorem isSubProbabilityMeasure_iff (μ : Measure α) :
    IsSubProbabilityMeasure μ ↔ μ Set.univ ≤ 1 :=
  ⟨fun hμ ↦ hμ.measure_univ_le_one, fun hμ ↦ ⟨hμ⟩⟩

/-- A sub-probability measure is finite because its total mass is bounded by `1`. -/
instance IsSubProbabilityMeasure.isFiniteMeasure (μ : Measure α)
    [hμ : IsSubProbabilityMeasure μ] : IsFiniteMeasure μ :=
  ⟨lt_of_le_of_lt hμ.measure_univ_le_one ENNReal.one_lt_top⟩

end MeasureTheory

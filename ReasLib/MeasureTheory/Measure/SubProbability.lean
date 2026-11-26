module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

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

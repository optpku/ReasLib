module

public import Mathlib.Probability.UniformOn

public section

open Set MeasureTheory

namespace ProbabilityTheory

/-- On a finite measurable space with measurable singletons, the uniform distribution on the
whole space assigns a set its cardinality divided by the cardinality of the space. -/
theorem uniformOn_univ_apply_eq_encard_div {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype Ω] (A : Set Ω) :
    uniformOn (Set.univ : Set Ω) A = A.encard / Fintype.card Ω := by
  rw [uniformOn_univ, Measure.count_apply (Set.toFinite A).measurableSet]

end ProbabilityTheory

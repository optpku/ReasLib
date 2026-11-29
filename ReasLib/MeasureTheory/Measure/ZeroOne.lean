module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

namespace MeasureTheory.Measure

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]

/-- A σ-algebra `I` is trivial with respect to a probability measure `P` if every
`I`-measurable event has `P`-measure zero or one. -/
def IsTrivialOn (P : Measure Ω) [IsProbabilityMeasure P] (I : MeasurableSpace Ω) : Prop :=
  ∀ A : Set Ω, MeasurableSet[I] A → P A = 0 ∨ P A = 1

/-- Triviality on `I` is equivalent to each `I`-measurable event having measure zero or one. -/
theorem isTrivialOn_iff (P : Measure Ω) [IsProbabilityMeasure P] (I : MeasurableSpace Ω) :
    IsTrivialOn (mΩ := mΩ) P I ↔ ∀ A : Set Ω, MeasurableSet[I] A → P A = 0 ∨ P A = 1 :=
  Iff.rfl

end MeasureTheory.Measure

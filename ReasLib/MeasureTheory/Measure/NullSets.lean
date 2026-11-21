module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous

@[expose] public section

namespace MeasureTheory.Measure

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The family of all sets of `μ`-measure zero, including subsets of measurable `μ`-null sets. -/
def nullSets (μ : Measure Ω) : Set (Set Ω) :=
  {N | μ N = 0}

/-- Membership in `μ.nullSets` is equivalent to having `μ`-measure zero. -/
theorem mem_nullSets {μ : Measure Ω} {N : Set Ω} :
    N ∈ μ.nullSets ↔ μ N = 0 :=
  Iff.rfl

/-- A set belongs to `μ.nullSets` exactly when it is contained in a measurable set of
`μ`-measure zero. -/
theorem mem_nullSets_iff_exists_measurable_superset {μ : Measure Ω} {N : Set Ω} :
    N ∈ μ.nullSets ↔ ∃ A : Set Ω, N ⊆ A ∧ MeasurableSet A ∧ μ A = 0 := by
  rw [mem_nullSets]
  exact MeasureTheory.exists_measurable_superset_iff_measure_eq_zero.symm

/-- Two measures induce the same almost-everywhere filter exactly when each is absolutely
continuous with respect to the other. -/
theorem ae_eq_iff_mutually_absolutelyContinuous {μ ν : Measure Ω} :
    ae μ = ae ν ↔ μ ≪ ν ∧ ν ≪ μ := by
  rw [le_antisymm_iff, ae_le_iff_absolutelyContinuous, ae_le_iff_absolutelyContinuous]

end MeasureTheory.Measure

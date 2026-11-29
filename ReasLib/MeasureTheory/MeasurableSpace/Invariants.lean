module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants

open scoped MeasureTheory

namespace MeasurableSpace

universe u

-- Measurable singleton fibers detect pointwise equality. Conversely, pointwise
-- invariance makes every measurable preimage strictly invariant.
/-- An ambient-measurable real-valued function is measurable for the invariant σ-algebra
of a self-map `τ` if and only if it is pointwise invariant under `τ`. -/
public theorem measurable_invariants_iff_comp_eq
    {Ω : Type u} [MeasurableSpace Ω] {τ : Ω → Ω} {f : Ω → ℝ}
    (hf : Measurable f) :
    Measurable[MeasurableSpace.invariants τ] f ↔ f ∘ τ = f := by
  constructor
  · exact MeasurableSpace.comp_eq_of_measurable_invariants
  · intro hcomp
    rw [MeasurableSpace.measurable_invariants_dom]
    refine ⟨hf, ?_⟩
    intro s _
    rw [hcomp]

end MeasurableSpace

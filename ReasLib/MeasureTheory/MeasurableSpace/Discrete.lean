module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

namespace MeasurableSpace

universe u

/-- A measurable space is countable and discrete if and only if it is countable and every
subset is measurable. -/
public theorem countable_discrete_iff (Ω : Type u) [MeasurableSpace Ω] :
    (Countable Ω ∧ DiscreteMeasurableSpace Ω) ↔ Countable Ω ∧ ∀ s : Set Ω, MeasurableSet s := by
  constructor
  · rintro ⟨hΩ, hdiscrete⟩
    exact ⟨hΩ, fun s ↦ @MeasurableSet.of_discrete Ω _ hdiscrete s⟩
  · rintro ⟨hΩ, hs⟩
    exact ⟨hΩ, ⟨hs⟩⟩

end MeasurableSpace

/-- A map into a countable discrete measurable space is measurable if and only if every
singleton fiber is measurable. -/
public theorem measurable_iff_preimage_singleton_of_countable
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Countable Ω']
    [DiscreteMeasurableSpace Ω'] {X : Ω → Ω'} :
    Measurable X ↔ ∀ ω' : Ω', MeasurableSet (X ⁻¹' ({ω'} : Set Ω')) := by
  constructor
  · intro hX ω'
    have hsingleton : MeasurableSet ({ω'} : Set Ω') := MeasurableSet.of_discrete
    exact hsingleton.preimage hX
  · intro hX
    exact measurable_to_countable' hX

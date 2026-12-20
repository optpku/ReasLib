/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Discrete measurable spaces

The module characterizes countable discrete measurable spaces by measurability of
every subset. A map into such a space is measurable exactly when its singleton
fibers are measurable. Every map out of the full sigma-algebra or into the trivial
sigma-algebra is measurable.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 1.
-/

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

/-- Every map from a space with the full σ-algebra or into a space with the trivial
σ-algebra is measurable. -/
public theorem measurable_of_source_top_or_target_bot
    {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω'] (X : Ω → Ω')
    (h : mΩ = ⊤ ∨ mΩ' = ⊥) : Measurable X := by
  rcases h with hΩ | hΩ'
  · subst mΩ
    exact measurable_from_top
  · subst mΩ'
    intro s hs
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl <;> simp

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

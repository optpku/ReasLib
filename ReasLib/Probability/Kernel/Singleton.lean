/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Singleton masses under kernel composition

The mass of a target singleton under a composite kernel is bounded below by
the product of the two singleton masses along any fixed intermediate state.
In particular, two positive singleton transitions yield a positive transition
under composition.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]

/-- If `κ` assigns positive mass to `{y}` at `x` and `η` assigns positive mass to `{z}`
at `y`, then the composition `η ∘ₖ κ` assigns positive mass to `{z}` at `x`. -/
lemma compSingletonMass_pos_of_posSingletonMass
    {κ η : Kernel E E} {x y z : E}
    (hxy : 0 < κ x ({y} : Set E)) (hyz : 0 < η y ({z} : Set E)) :
    0 < (η ∘ₖ κ) x ({z} : Set E) := by
  have hmeas : Measurable fun w : E ↦ η w ({z} : Set E) :=
    Kernel.measurable_coe η (MeasurableSet.singleton z)
  have hySupport : y ∈ Function.support fun w : E ↦ η w ({z} : Set E) := by
    simpa [Function.mem_support] using hyz.ne'
  have hsupportPos :
      0 < (κ x) (Function.support fun w : E ↦ η w ({z} : Set E)) :=
    measure_pos_of_superset (Set.singleton_subset_iff.mpr hySupport) hxy.ne'
  -- Proof comment: the composition integral is positive because the support already contains the
  -- intermediate state carrying positive tail mass.
  rw [Kernel.comp_apply' _ _ _ (MeasurableSet.singleton z)]
  rw [MeasureTheory.lintegral_pos_iff_support hmeas]
  exact hsupportPos

/-- The contribution through the intermediate state `y` bounds below the mass of
`{z}` under the composition of `κ` followed by `η`. -/
lemma mul_singletonMass_le_compSingletonMass
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    (κ : Kernel α β) (η : Kernel β γ) (x : α) (y : β) (z : γ) :
    κ x ({y} : Set β) * η y ({z} : Set γ) ≤ (η ∘ₖ κ) x ({z} : Set γ) := by
  rw [Kernel.comp_apply' _ _ _ (MeasurableSet.singleton z)]
  calc
    κ x ({y} : Set β) * η y ({z} : Set γ) =
        ∫⁻ w in ({y} : Set β), η w ({z} : Set γ) ∂(κ x) := by
      rw [MeasureTheory.lintegral_singleton, mul_comm]
    _ ≤ ∫⁻ w, η w ({z} : Set γ) ∂(κ x) := by
      simpa only [Measure.restrict_univ] using
        (MeasureTheory.lintegral_mono_set (μ := κ x) (f := fun w ↦ η w ({z} : Set γ))
          (Set.subset_univ ({y} : Set β)))

end ProbabilityTheory

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.AEMeasurable

/-!
# Measurability on countable covers

A countable measurable cover of a space gives a measurable map to the natural numbers
by assigning each point its first covering index. Its fibers are the disjointed pieces
of the cover.

A function is almost everywhere measurable if, on each member of a countable
null-measurable cover of a conull set, it agrees with an almost everywhere measurable
function.
-/

public section

namespace MeasureTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

open Set in
/-- Measurability can be tested on the pieces of a countable measurable cover. -/
theorem measurable_of_countable_cover
    {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable ι]
    (f : α → β) (pieces : ι → Set α) (hpieces : ∀ i, MeasurableSet (pieces i))
    (hunion : (⋃ i, pieces i) = univ) (hf : ∀ i, Measurable ((pieces i).domRestrict f)) :
    Measurable f := by
  let g : ∀ i, pieces i → β := fun i ↦ (pieces i).domRestrict f
  have hcompat : ∀ (i j) (x : α) (hi : x ∈ pieces i) (hj : x ∈ pieces j),
      g i ⟨x, hi⟩ = g j ⟨x, hj⟩ := fun _ _ _ _ _ ↦ rfl
  have hlift : Measurable (liftCover pieces g hcompat hunion) :=
    measurable_liftCover pieces hpieces g hf hcompat hunion
  have heq : liftCover pieces g hcompat hunion = f := by
    funext x
    obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hunion x
    exact liftCover_of_mem hi
  rwa [heq] at hlift

/-- A countable measurable cover admits a measurable natural-valued index whose singleton fibers
are exactly the disjointed pieces of the cover. -/
lemma exists_measurable_index_of_countable_cover (F : ℕ → Set Ω)
    (hFmeas : ∀ n, MeasurableSet (F n)) (hFuniv : (⋃ n, F n) = Set.univ) :
    ∃ K : Ω → ℕ, Measurable K ∧ ∀ n : ℕ, K ⁻¹' {n} = disjointed F n := by
  classical
  have hcover : ∀ x, ∃ n, x ∈ F n := by
    intro x
    have hx : x ∈ ⋃ n, F n := by simp [hFuniv]
    simpa using Set.mem_iUnion.mp hx
  refine ⟨fun x ↦ Nat.find (hcover x), measurable_find hcover hFmeas, ?_⟩
  intro n
  -- The chosen minimal index has singleton fibers equal to the disjointed partition pieces.
  simpa [hcover] using (preimage_find_eq_disjointed F hcover n)

/-- A function is almost everywhere measurable if it agrees on each member of a
countable null-measurable conull cover with an almost everywhere measurable function. -/
lemma aemeasurable_of_eq_on_countable_cover
    {μ : Measure Ω} {ι E : Type*} [Countable ι] [MeasurableSpace E]
    (sets : ι → Set Ω) (hsets : ∀ i, NullMeasurableSet (sets i) μ)
    (hcover : ∀ᵐ omega ∂μ, omega ∈ ⋃ i, sets i)
    (selected : ι → Ω → E) (returned : Ω → E)
    (hselected : ∀ i, AEMeasurable (selected i) μ)
    (heq : ∀ i omega, omega ∈ sets i → returned omega = selected i omega) :
    AEMeasurable returned μ := by
  have hrestricted : AEMeasurable returned (μ.restrict (⋃ i, sets i)) := by
    rw [aemeasurable_iUnion_iff]
    intro i
    have hselectedRestricted :
        AEMeasurable (selected i) (μ.restrict (sets i)) :=
      (hselected i).mono_measure Measure.restrict_le_self
    have heqAE : selected i =ᵐ[μ.restrict (sets i)] returned :=
      (ae_restrict_mem₀ (hsets i)).mono fun omega homega ↦
        (heq i omega homega).symm
    exact hselectedRestricted.congr heqAE
  have hmeasure : μ.restrict (⋃ i, sets i) = μ :=
    Measure.restrict_eq_self_of_ae_mem hcover
  rwa [hmeasure] at hrestricted

end MeasureTheory

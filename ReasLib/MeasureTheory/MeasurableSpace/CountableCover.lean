module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.AEMeasurable

public section

namespace MeasureTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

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

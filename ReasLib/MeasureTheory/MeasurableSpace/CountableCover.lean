module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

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

end MeasureTheory

/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Measure

/-!
# Integration over convex sets

For Haar measure in finite dimension it suffices to work in the interior. This
applies even to convex sets with empty interior or nonmeasurable boundary subsets.
-/

public section

open Set MeasureTheory MeasureTheory.Measure Filter
open scoped Topology

namespace Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : Set E} {μ : Measure E} [IsAddHaarMeasure μ]

theorem restrict_interior (hs : Convex ℝ s) (μ : Measure E) [IsAddHaarMeasure μ] :
    μ.restrict (interior s) = μ.restrict s := by
  refine Measure.restrict_congr_set (ae_eq_set.mpr ⟨?_, ?_⟩)
  · rw [sdiff_eq_empty.mpr interior_subset, measure_empty]
  · apply measure_mono_null _ (hs.addHaar_frontier μ)
    exact fun _ hx ↦ ⟨subset_closure hx.1, hx.2⟩

theorem ae_mem_interior (hs : Convex ℝ s) : ∀ᵐ x ∂μ.restrict s, x ∈ interior s := by
  rw [← hs.restrict_interior μ]
  exact ae_restrict_mem isOpen_interior.measurableSet

theorem ae_mem_nhds (hs : Convex ℝ s) : ∀ᵐ x ∂μ.restrict s, s ∈ 𝓝 x :=
  hs.ae_mem_interior.mono fun _ hx ↦ mem_interior_iff_mem_nhds.mp hx

theorem ae_eventuallyEq (hs : Convex ℝ s) {β : Type*} {u v : E → β} (h : EqOn u v s) :
    ∀ᵐ x ∂μ.restrict s, u =ᶠ[𝓝 x] v :=
  hs.ae_mem_nhds.mono fun _ hx ↦ h.eventuallyEq_of_mem hx

end Convex

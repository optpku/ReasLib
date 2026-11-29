module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-- The preimage of an exposed subset under a continuous linear map is exposed in the
preimage of the ambient set. If the exposed preimage is nonempty, composing an exposing
functional with the map gives a functional with exactly that preimage as its maximizers. -/
public theorem IsExposed.preimage_continuousLinearMap
    {𝕜 E F : Type*} [TopologicalSpace 𝕜] [Semiring 𝕜] [Preorder 𝕜]
    [AddCommMonoid E] [TopologicalSpace E] [Module 𝕜 E]
    [AddCommMonoid F] [TopologicalSpace F] [Module 𝕜 F]
    {A B : Set F} (h : IsExposed 𝕜 A B) (f : E →L[𝕜] F) :
    IsExposed 𝕜 (f ⁻¹' A) (f ⁻¹' B) := by
  rintro ⟨w, hw⟩
  obtain ⟨l, hB⟩ := h ⟨f w, hw⟩
  change f w ∈ B at hw
  rw [hB] at hw
  refine ⟨l.comp f, ?_⟩
  rw [hB]
  ext x
  change (f x ∈ A ∧ ∀ y ∈ A, l y ≤ l (f x)) ↔
    (f x ∈ A ∧ ∀ y : E, f y ∈ A → l (f y) ≤ l (f x))
  constructor
  · rintro ⟨hx, hmax⟩
    exact ⟨hx, fun y hy ↦ hmax (f y) hy⟩
  · rintro ⟨hx, hmax⟩
    exact ⟨hx, fun y hy ↦ (hw.2 y hy).trans (hmax w hw.1)⟩

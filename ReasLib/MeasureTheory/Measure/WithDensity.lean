module

public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

public section

open scoped MeasureTheory ENNReal

namespace MeasureTheory.Measure

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- If two measurable densities with respect to a measure `μ` define the same σ-finite
measure `ν`, then they agree `μ`-almost everywhere. -/
theorem ae_eq_of_withDensity_eq {μ ν : Measure Ω} [SigmaFinite ν]
    {f₁ f₂ : Ω → ℝ≥0∞} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (h₁ : μ.withDensity f₁ = ν) (h₂ : μ.withDensity f₂ = ν) :
    f₁ =ᵐ[μ] f₂ := by
  have h_spanning :
      ∀ n, ∀ᵐ x ∂μ, x ∈ spanningSets ν n → f₁ x = f₂ x := by
    intro n
    let s := spanningSets ν n
    have hs : MeasurableSet s := measurableSet_spanningSets ν n
    have hνs : ν s < ∞ := measure_spanningSets_lt_top ν n
    have h_restrict :
        (μ.restrict s).withDensity f₁ = (μ.restrict s).withDensity f₂ := by
      rw [← restrict_withDensity hs, h₁, ← h₂, restrict_withDensity hs]
    have hf₁_lt_top : ∫⁻ x, f₁ x ∂μ.restrict s ≠ ∞ := by
      rw [← withDensity_apply _ hs, h₁]
      exact hνs.ne
    exact (ae_restrict_iff' hs).mp <|
      (withDensity_eq_iff hf₁.aemeasurable.restrict hf₂.aemeasurable.restrict hf₁_lt_top).mp
        h_restrict
  filter_upwards [ae_all_iff.2 h_spanning] with x hx
  exact hx (spanningSetsIndex ν x) (mem_spanningSetsIndex ν x)

section

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The first projection of a product of s-finite measures weighted by a measurable density
has density given by integrating out the second coordinate. -/
theorem map_fst_prod_withDensity (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    {f : α → β → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ((μ.prod ν).withDensity (Function.uncurry f)).map Prod.fst =
      μ.withDensity (fun x ↦ ∫⁻ y, f x y ∂ν) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs]
  have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set β) := by
    ext z
    simp
  rw [hpre, setLIntegral_prod _ hf.aemeasurable.restrict]
  simp [Measure.restrict_univ, Function.uncurry]

end

end MeasureTheory.Measure

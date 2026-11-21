module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

public section

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- Fixing the first coordinate of a measurable set in a product gives a measurable section
in the second factor. -/
theorem MeasurableSet.preimage_prodMk_left
    {A : Set (Ω₁ × Ω₂)} (hA : MeasurableSet A) (ω₁ : Ω₁) :
    MeasurableSet {ω₂ : Ω₂ | (ω₁, ω₂) ∈ A} := by
  simpa only [Set.preimage] using hA.preimage (measurable_prodMk_left (x := ω₁))

/-- Fixing the second coordinate of a measurable set in a product gives a measurable section
in the first factor. -/
theorem MeasurableSet.preimage_prodMk_right
    {A : Set (Ω₁ × Ω₂)} (hA : MeasurableSet A) (ω₂ : Ω₂) :
    MeasurableSet {ω₁ : Ω₁ | (ω₁, ω₂) ∈ A} := by
  simpa only [Set.preimage] using hA.preimage (measurable_prodMk_right (y := ω₂))

variable {γ : Type*} [MeasurableSpace γ]

/-- Fixing the first coordinate of a measurable function on a product gives a measurable
function on the second factor. -/
theorem Measurable.comp_prodMk_left
    {f : Ω₁ × Ω₂ → γ} (hf : Measurable f) (ω₁ : Ω₁) :
    Measurable (fun ω₂ : Ω₂ ↦ f (ω₁, ω₂)) :=
  hf.comp measurable_prodMk_left

/-- Fixing the second coordinate of a measurable function on a product gives a measurable
function on the first factor. -/
theorem Measurable.comp_prodMk_right
    {f : Ω₁ × Ω₂ → γ} (hf : Measurable f) (ω₂ : Ω₂) :
    Measurable (fun ω₁ : Ω₁ ↦ f (ω₁, ω₂)) :=
  hf.comp measurable_prodMk_right

module

public import Mathlib.Probability.Kernel.Composition.Prod

public section

noncomputable section

namespace ProbabilityTheory.Kernel

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}
variable [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- The kernel obtained by pairing the input `x` with a `κ x`-sample and then applying the
`x`-dependent transform `fun (x, y) ↦ g x y`. -/
@[expose] def mapWithInput (κ : Kernel α β) (g : α → β → γ) : Kernel α γ :=
  (Kernel.id ×ₖ κ).map (Function.uncurry g)

/-- The input-dependent pushforward of an s-finite kernel is s-finite. -/
instance IsSFiniteKernel.mapWithInput (κ : Kernel α β) [IsSFiniteKernel κ] (g : α → β → γ) :
    IsSFiniteKernel (mapWithInput κ g) := by
  rw [Kernel.mapWithInput]
  infer_instance

/-- For an s-finite kernel `κ` and jointly measurable `g`, `Kernel.mapWithInput κ g x`
is the pushforward of `κ x` by `g x`. -/
theorem mapWithInput_apply
    (κ : Kernel α β) [IsSFiniteKernel κ] {g : α → β → γ}
    (hg : Measurable (Function.uncurry g)) (x : α) :
    mapWithInput κ g x = (κ x).map (g x) := by
  -- Unfold the kernel transform and evaluate it on measurable sets.
  ext s hs
  rw [mapWithInput, Kernel.map_apply' _ hg x hs]
  rw [Kernel.id_prod_apply' (κ := κ) x (s := Function.uncurry g ⁻¹' s) (hs := hg hs)]
  exact (MeasureTheory.Measure.map_apply hg.of_uncurry_left hs).symm

end ProbabilityTheory.Kernel

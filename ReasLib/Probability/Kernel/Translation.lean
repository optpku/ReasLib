module

public import ReasLib.Probability.Kernel.MapWithInput
public import Mathlib.MeasureTheory.Group.Convolution

public section

open MeasureTheory
open scoped MeasureTheory ProbabilityTheory

namespace ProbabilityTheory.Kernel

variable {E : Type*} [AddMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]

/-- The translation kernel of an s-finite measure `μ` sends `x` to the pushforward of
`μ` by `y ↦ x + y`, equivalently to the convolution `δ_x ∗ μ`. -/
@[expose] noncomputable def translate (μ : Measure E) [SFinite μ] : Kernel E E :=
  (Kernel.const E μ).mapWithInput (· + ·)

/-- At `x`, the translation kernel is the convolution of the Dirac mass at `x` with `μ`. -/
theorem translate_apply (μ : Measure E) [SFinite μ] (x : E) :
    translate μ x = Measure.dirac x ∗ μ := by
  rw [translate, mapWithInput_apply _ measurable_add, Kernel.const_apply]
  exact (Measure.dirac_conv x μ).symm

/-- Translating a probability measure yields a Markov kernel, since measurable pushforward
preserves probability. -/
instance isMarkovKernel_translate (μ : Measure E) [IsProbabilityMeasure μ] :
    IsMarkovKernel (translate μ) := by
  rw [translate, mapWithInput]
  exact Kernel.IsMarkovKernel.map _ measurable_add

end ProbabilityTheory.Kernel

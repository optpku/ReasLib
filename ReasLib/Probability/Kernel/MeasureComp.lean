module

public import Mathlib.Probability.Kernel.Composition.CompNotation

public section

open ProbabilityTheory
open scoped ProbabilityTheory ENNReal

namespace MeasureTheory.Measure

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]

/-- On a measurable set `A`, the composition of a measure `μ` and a kernel `X` is
the nonnegative integral of the kernel evaluations `X ω A` against `μ`. -/
theorem bind_kernel_apply (μ : Measure Ω) (X : Kernel Ω E) {A : Set E}
    (hA : MeasurableSet A) : (X ∘ₘ μ) A = ∫⁻ ω, X ω A ∂μ :=
  Measure.bind_apply hA X.aemeasurable

end MeasureTheory.Measure

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace MeasureTheory

universe u

variable {α : Type u} [MeasurableSpace α] {μ : Measure α}

/-- If two real-valued functions are integrable, then every pointwise real linear combination
`a • f + b • g` is integrable. -/
theorem integrable_linear_combination {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (a b : ℝ) : Integrable (a • f + b • g) μ := by
  exact (hf.smul a).add (hg.smul b)

end MeasureTheory

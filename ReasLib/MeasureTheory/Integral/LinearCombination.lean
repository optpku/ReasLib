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

/-- A finite sum of integrable functions into a normed additive group is integrable. -/
theorem integrable_fintype_sum {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [Fintype ι] {f : ι → α → E} (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i, f i x) μ :=
  integrable_finsetSum _ (fun i _ ↦ hf i)

end MeasureTheory

module

public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

public section

open MeasureTheory

noncomputable section

namespace ProbabilityTheory

universe u

variable {E : Type u} [MeasurableSpace E]

/-- The set of probability measures whose underlying measures are invariant under the kernel
`p`. -/
@[expose] def invariantDistributions (p : Kernel E E) : Set (ProbabilityMeasure E) :=
  {μ | Kernel.Invariant p (μ : Measure E)}

/-- A probability measure belongs to `invariantDistributions p` exactly when its underlying
measure is invariant under `p`. -/
theorem mem_invariantDistributions_iff (p : Kernel E E) (μ : ProbabilityMeasure E) :
    μ ∈ invariantDistributions p ↔ Kernel.Invariant p (μ : Measure E) := by
  rfl

end ProbabilityTheory

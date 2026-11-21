module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Trace

public section

noncomputable section

namespace FilterRegularization

universe u v

variable {ι : Type u} [Fintype ι]
variable {H : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The noise-amplification term attached to a reconstruction operator `R` is the finite-dimensional
trace `trace (R† ∘ R)` on the data space. -/
@[expose]
def noiseAmplificationTrace (R : EuclideanSpace ℝ ι →L[ℝ] H) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ ι) ((R.adjoint.comp R).toLinearMap)

/-- The noise-amplification trace equals the trace of `R.adjoint.comp R` on the data space. -/
theorem noiseAmplificationTrace_eq_trace_adjoint_comp
    (R : EuclideanSpace ℝ ι →L[ℝ] H) :
    noiseAmplificationTrace R =
      LinearMap.trace ℝ (EuclideanSpace ℝ ι) ((R.adjoint.comp R).toLinearMap) := by
  rfl

end FilterRegularization

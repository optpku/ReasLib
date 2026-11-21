module

public import Mathlib.Probability.Moments.MGFAnalytic

public section

open MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- For a finite measure `P`, the set of real parameters `t` for which
`ω ↦ exp (t * X ω)` is integrable with respect to `P` is a nonempty interval. -/
theorem nonempty_ordConnected_integrableExpSet (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → ℝ) :
    (integrableExpSet X P).Nonempty ∧ OrdConnected (integrableExpSet X P) := by
  refine ⟨⟨0, ?_⟩, convex_integrableExpSet.ordConnected⟩
  change Integrable (fun ω ↦ Real.exp (0 * X ω)) P
  simpa only [zero_mul, Real.exp_zero] using (integrable_const (μ := P) (1 : ℝ))

/-- For an arbitrary measure `P`, the cumulant-generating function `cgf X P`, the logarithm of
the exponential integral, is infinitely differentiable on the interior of the set of parameters
`t` for which `ω ↦ exp (t * X ω)` is integrable with respect to `P`. -/
theorem contDiffOn_cgf (P : Measure Ω) (X : Ω → ℝ) :
    ContDiffOn ℝ ⊤ (cgf X P) (interior (integrableExpSet X P)) :=
  analyticOn_cgf.contDiffOn_of_completeSpace

end ProbabilityTheory

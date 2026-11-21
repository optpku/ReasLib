module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import ReasLib.Analysis.InverseProblems.RegularizationError

public section

noncomputable section

namespace FilterRegularization

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The expected squared estimation error is the Bochner integral of
`‖estimationError R K fTrue (η ω)‖ ^ 2` against the measure `μ`. -/
@[expose]
def expectedSqEstimationError (μ : MeasureTheory.Measure Ω)
    (R : F →L[ℝ] H) (K : H →L[ℝ] F) (fTrue : H) (η : Ω → F) : ℝ :=
  ∫ ω, ‖estimationError R K fTrue (η ω)‖ ^ 2 ∂μ

/-- The expected squared estimation error equals the integral of the squared norm
of the estimation error against `μ`. -/
theorem expectedSqEstimationError_def (μ : MeasureTheory.Measure Ω)
    (R : F →L[ℝ] H) (K : H →L[ℝ] F) (fTrue : H) (η : Ω → F) :
    expectedSqEstimationError μ R K fTrue η =
      ∫ ω, ‖estimationError R K fTrue (η ω)‖ ^ 2 ∂μ := by
  rfl

end FilterRegularization

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Notation

public section

noncomputable section

open scoped ProbabilityTheory

namespace ProbabilityTheory

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {n : Type v} [Fintype n]

/-- The minimum-variance linear objective `μ[fun ω ↦ ‖Xhat ω - X ω‖ ^ 2]`. -/
@[expose]
def minimumVarianceLinearObjective (μ : MeasureTheory.Measure Ω)
    (X : Ω → EuclideanSpace ℝ n) (Xhat : Ω → EuclideanSpace ℝ n) : ℝ :=
  μ[fun ω ↦ ‖Xhat ω - X ω‖ ^ 2]

/-- The defining formula for `minimumVarianceLinearObjective`. -/
theorem minimumVarianceLinearObjective_def (μ : MeasureTheory.Measure Ω)
    (X : Ω → EuclideanSpace ℝ n) (Xhat : Ω → EuclideanSpace ℝ n) :
    minimumVarianceLinearObjective μ X Xhat = μ[fun ω ↦ ‖Xhat ω - X ω‖ ^ 2] := rfl

end ProbabilityTheory

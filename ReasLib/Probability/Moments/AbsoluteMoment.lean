module

public import Mathlib.Probability.Moments.Basic

public section

open MeasureTheory
open scoped ProbabilityTheory

noncomputable section

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The kth absolute moment of a real random variable is the kth moment of its absolute value. -/
@[expose] def absoluteMoment (X : Ω → ℝ) (k : ℕ) (μ : Measure Ω) : ℝ :=
  moment (fun ω ↦ |X ω|) k μ

/-- The kth absolute moment is the expectation of `|X|^k`. -/
theorem absoluteMoment_eq_expectation_abs_pow (X : Ω → ℝ) (k : ℕ) (μ : Measure Ω) :
    absoluteMoment X k μ = μ[fun ω ↦ |X ω| ^ k] := by
  simp [absoluteMoment, moment_def]

end ProbabilityTheory

module

public import Mathlib.Probability.Moments.Variance

public section

open MeasureTheory
open scoped ProbabilityTheory

universe u

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

/-- A square-integrable real random variable on a probability space has variance zero
exactly when it equals its expectation almost surely. -/
theorem variance_eq_zero_iff_ae_eq_integral (hX : MemLp X 2 μ) :
    Var[X; μ] = 0 ↔ X =ᵐ[μ] fun _ ↦ μ[X] := by
  constructor
  · exact ae_eq_integral_of_variance_eq_zero hX
  · intro hX_const
    rw [variance_congr hX_const, variance_eq_integral measurable_const.aemeasurable]
    simp

/-- For a square-integrable real random variable on a probability space, the expected squared
distance to any constant `x` is at least its variance. The expectation attains this bound. -/
theorem variance_le_integral_sub_sq (hX : MemLp X 2 μ) (x : ℝ) :
    Var[X; μ] ≤ μ[fun ω ↦ (X ω - x) ^ 2] := by
  let Y : Ω → ℝ := fun ω ↦ X ω - x
  have hY : MemLp Y 2 μ := hX.sub (memLp_const x)
  calc
    Var[X; μ] = Var[Y; μ] := (variance_sub_const hX.aestronglyMeasurable x).symm
    _ ≤ μ[fun ω ↦ (X ω - x) ^ 2] := variance_le_expectation_sq hY.aestronglyMeasurable

/-- Under a probability measure, the second moment of a square-integrable real random variable
dominates the square of its expectation. -/
theorem sq_integral_le_integral_sq (hX : MemLp X 2 μ) :
    μ[X] ^ 2 ≤ μ[X ^ 2] := by
  rw [← sub_nonneg, ← variance_eq_sub hX]
  exact variance_nonneg X μ

end ProbabilityTheory

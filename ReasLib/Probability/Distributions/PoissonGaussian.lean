module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic

public section

open MeasureTheory
open scoped NNReal

noncomputable section

namespace Blur2D

/-- The single-pixel Poisson–Gaussian noise law on `ℝ`, given by additive convolution of
the real-valued Poisson count of rate `gij` with a centered Gaussian of variance `σ2`. -/
@[expose] def pixelNoiseLaw (gij σ2 : ℝ≥0) : Measure ℝ :=
  (ProbabilityTheory.poissonMeasure gij).map (Nat.cast : ℕ → ℝ) ∗
    ProbabilityTheory.gaussianReal 0 σ2

/-- The noise law convolves the Poisson measure pushed forward by the natural-number cast
with the Gaussian measure of mean zero and variance `σ2`. -/
theorem pixelNoiseLaw_def (gij σ2 : ℝ≥0) :
    pixelNoiseLaw gij σ2 =
      (ProbabilityTheory.poissonMeasure gij).map (Nat.cast : ℕ → ℝ) ∗
        ProbabilityTheory.gaussianReal 0 σ2 := rfl

end Blur2D

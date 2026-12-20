/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Single-pixel Poisson–Gaussian noise

`Blur2D.pixelNoiseLaw` models a real-valued pixel observation as the sum
of a Poisson count and independent centered Gaussian noise. The Poisson
parameter is the pixel intensity and the Gaussian variance controls the
additive noise. The law is the convolution of the Poisson measure pushed
forward to `ℝ` and the Gaussian measure.
-/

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

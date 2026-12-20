/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import ReasLib.Probability.ConvolutionSemigroup

/-!
# The Poisson convolution semigroup

For a fixed nonnegative rate `θ`, the family at time `t ≥ 0` is the
Poisson law on `ℕ` with parameter `θ * t`. Convolving the time-`s` and
time-`t` laws adds their parameters, giving the time-`s + t` law.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 17.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- At each nonnegative time `t`, the Poisson family of rate `θ` assigns the probability
measure on `ℕ` with Poisson parameter `θ * t`. -/
@[expose] noncomputable def poissonConvolutionSemigroup (θ : NNReal) :
    NNReal → ProbabilityMeasure ℕ :=
  fun t ↦ ⟨poissonMeasure (θ * t), inferInstance⟩

/-- The underlying measure at time `t` of the Poisson family of rate `θ` is the Poisson measure
with parameter `θ * t`. -/
@[simp] theorem poissonConvolutionSemigroup_toMeasure (θ t : NNReal) :
    (poissonConvolutionSemigroup θ t : Measure ℕ) = poissonMeasure (θ * t) :=
  rfl

/-- The Poisson laws on `ℕ` with parameters `θ * t` form a convolution semigroup in the
nonnegative time variable `t`. -/
instance instIsConvolutionSemigroupPoisson (θ : NNReal) :
    IsConvolutionSemigroup (poissonConvolutionSemigroup θ) where
  convolution_eq s t := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_mul, poissonConvolutionSemigroup_toMeasure,
      poissonMeasure_conv_poissonMeasure, mul_add]

end ProbabilityTheory

module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import ReasLib.Probability.ConvolutionSemigroup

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

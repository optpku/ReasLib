module

public import ReasLib.Analysis.Convex.BoltzmannEntropy
public import ReasLib.Analysis.Convex.IntegralFunctional
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

public section

open MeasureTheory

universe u

namespace ERealFunction

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

/-- On a finite measure space, the integral functional of the Boltzmann entropy integrand
belongs to `Γ₀` of the real `L²` space. -/
theorem boltzmannEntropy_integral_mem_gammaZero (hμ : μ Set.univ < ⊤) :
    integralFunctional μ boltzmannEntropy ∈ Γ₀(Ω →₂[μ] ℝ) :=
  integralFunctional_mem_gammaZero μ boltzmannEntropy boltzmannEntropy_mem_gammaZero (Or.inl hμ)

/-- On a probability space, the Boltzmann entropy integral functional belongs to `Γ₀`
of the real `L²` space. -/
theorem boltzmannEntropy_integral_mem_gammaZero_of_prob [IsProbabilityMeasure μ] :
    integralFunctional μ boltzmannEntropy ∈ Γ₀(Ω →₂[μ] ℝ) := by
  apply boltzmannEntropy_integral_mem_gammaZero
  simp [MeasureTheory.measure_univ]

end ERealFunction

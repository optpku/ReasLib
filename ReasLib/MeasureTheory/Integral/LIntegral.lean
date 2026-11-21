module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

public section

namespace MeasureTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The nonnegative integral of a weighted sum of two measurable functions is the weighted sum
of their integrals. The coefficients are arbitrary elements of `ENNReal`, where `∞ * 0 = 0`.
This follows by additivity on the scaled integrands and pulling each constant out of its integral. -/
theorem lintegral_const_mul_add_const_mul
    (μ : Measure Ω) (α β : ENNReal) {f g : Ω → ENNReal} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ ω, α * f ω + β * g ω ∂μ = α * ∫⁻ ω, f ω ∂μ + β * ∫⁻ ω, g ω ∂μ := by
  have hαf : Measurable (fun ω ↦ α * f ω) := measurable_const.mul hf
  calc
    ∫⁻ ω, α * f ω + β * g ω ∂μ = ∫⁻ ω, α * f ω ∂μ + ∫⁻ ω, β * g ω ∂μ := by
      exact lintegral_add_left hαf (fun ω ↦ β * g ω)
    _ = α * ∫⁻ ω, f ω ∂μ + β * ∫⁻ ω, g ω ∂μ := by
      rw [lintegral_const_mul α hf, lintegral_const_mul β hg]

end MeasureTheory

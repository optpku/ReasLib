module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public section

open scoped NNReal

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- For a measurable nonnegative density `f`, a real-valued function `g` is integrable
against the density measure of `μ` if and only if the pointwise product `g * f`
is integrable against `μ`. -/
theorem integrable_withDensity_iff_integrable_mul {f : Ω → ℝ≥0} (hf : Measurable f)
    {g : Ω → ℝ} :
    Integrable g (μ.withDensity fun ω ↦ f ω) ↔ Integrable (fun ω ↦ g ω * (f ω : ℝ)) μ := by
  have h : Integrable g (μ.withDensity fun ω ↦ f ω) ↔
      Integrable (fun ω ↦ f ω • g ω) μ :=
    integrable_withDensity_iff_integrable_smul hf
  simpa only [NNReal.smul_def, smul_eq_mul, mul_comm] using h

/-- The Bochner integral of a real-valued function `g` against the density measure of `μ`
for a measurable nonnegative density `f` equals the integral of the pointwise product
`g * f` against `μ`. -/
theorem integral_withDensity_eq_integral_mul {f : Ω → ℝ≥0} (hf : Measurable f) (g : Ω → ℝ) :
    ∫ ω, g ω ∂(μ.withDensity fun ω ↦ f ω) = ∫ ω, g ω * (f ω : ℝ) ∂μ := by
  have h :
      ∫ ω, g ω ∂(μ.withDensity fun ω ↦ f ω) = ∫ ω, f ω • g ω ∂μ :=
    _root_.integral_withDensity_eq_integral_smul hf g
  simpa only [NNReal.smul_def, smul_eq_mul, mul_comm] using h

end MeasureTheory

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Distributions.Levy
public import ReasLib.Probability.StrongLaw

/-!
# Empirical averages for the Lévy distribution

For an independent sequence with the common distribution function `levyCDF`,
the empirical averages almost surely have no finite limit. The Lévy law is
supported on the nonnegative reals and has infinite mean. The strong law
for nonnegative, nonintegrable variables gives divergence to positive infinity.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 16.
-/

public section

open Filter MeasureTheory
open scoped MeasureTheory Topology

namespace ProbabilityTheory

universe u

/-- For independent real random variables with a common law of CDF `levyCDF`, the
positive-index empirical averages almost surely have no finite real limit. -/
theorem levy_average_ae_noFiniteLimit
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : ProbabilityMeasure ℝ) (hμ : cdf (μ : Measure ℝ) = levyCDF)
    (X : ℕ → Ω → ℝ) (h_indep : iIndepFun X P)
    (h_law : ∀ n : ℕ, HasLaw (X n) (μ : Measure ℝ) P) :
    ∀ᵐ ω ∂P, ¬ ∃ x : ℝ,
      Tendsto (fun n : ℕ+ ↦ partialSum X (n : ℕ) ω / (n : ℝ)) atTop (nhds x) := by
  have hEqμ := measure_eq_levyDistribution_of_cdf μ hμ
  have h_nonneg : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x := by
    simpa [hEqμ] using levyDistribution_nonneg_ae
  have h_notInt : ¬ Integrable id (μ : Measure ℝ) := by
    simpa [hEqμ] using not_integrable_id_levyDistribution
  have h_atTop := ae_tendsto_average_atTop_of_nonneg_of_not_integrable P μ X
    (fun _ _ hij ↦ h_indep.indepFun hij) h_law h_nonneg h_notInt
  filter_upwards [h_atTop] with ω hω
  rintro ⟨x, hx⟩
  exact not_tendsto_atTop_of_tendsto_nhds hx hω

end ProbabilityTheory

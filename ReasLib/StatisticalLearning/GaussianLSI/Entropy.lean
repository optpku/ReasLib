/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import ReasLib.Probability.Entropy.Functional

/-!
# Entropy of squared functions

The entropy of a pointwise square is the form used in logarithmic Sobolev inequalities.
For squares of integral one, the normalization term vanishes.
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators

noncomputable section

namespace LogSobolev

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The entropy of the pointwise square of `f` with respect to `μ`, as used in
logarithmic Sobolev inequalities. -/
def entropySquare (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  entropy μ (fun ω => (f ω)^2)

/-!
## Entropy and Squared Functions

For the log-Sobolev inequality, we work with entropy of f².
-/

/-- Squared entropy is definitionally the entropy of the pointwise square of `f`. -/
theorem entropySquare_eq (μ : Measure Ω) (f : Ω → ℝ) :
    entropySquare μ f = entropy μ (f · ^2) := rfl

/-- Under a probability measure `μ`, if the integral of `f²` is one then its entropy
is the integral of `f² log(f²)`. -/
theorem entropy_sq_normalized [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf_norm : ∫ ω, (f ω)^2 ∂μ = 1) :
    entropy μ (f · ^2) = ∫ ω, (f ω)^2 * log ((f ω)^2) ∂μ := by
  simp only [entropy, hf_norm, log_one, mul_zero, sub_zero]

/-- Under a probability measure `μ`, if `f` is almost everywhere nonzero and the
integral of `f²` is one, its squared entropy is twice the integral of `f² log |f|`. -/
theorem entropy_sq_abs_log [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf_norm : ∫ ω, (f ω)^2 ∂μ = 1)
    (hf_pos : ∀ᵐ ω ∂μ, f ω ≠ 0) :
    entropy μ (f · ^2) = 2 * ∫ ω, (f ω)^2 * log |f ω| ∂μ := by
  rw [entropy_sq_normalized hf_norm]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hf_pos] with ω _
  rw [Real.log_pow, Real.log_abs]
  ring

end LogSobolev

end

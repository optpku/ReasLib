/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

/-!
# Approximating integrals on sets of finite measure

Given an integrable real function and a positive tolerance, there is a measurable
set of finite measure outside which the integral of the absolute value is below
that tolerance. The integral over the set then approximates the integral over the
whole space to within the same tolerance.
-/

public section

namespace MeasureTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

/-- For an integrable real-valued function and a positive tolerance `ε`, there is a measurable
set of finite measure on whose complement the integral of the absolute value is less than `ε`. -/
theorem Integrable.exists_setIntegral_abs_compl_lt
    {f : Ω → ℝ} (hf : Integrable f μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set Ω, MeasurableSet A ∧ μ A < ⊤ ∧
      ∫ x in Aᶜ, |f x| ∂μ < ε := by
  -- Convert the L¹ assumption into finiteness of the lower integral of the extended norm.
  have hfin : (∫⁻ x, ‖f x‖ₑ ∂μ) ≠ ⊤ := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm hf]
    exact ENNReal.ofReal_ne_top
  -- Lower-integral truncation supplies a measurable set with small complementary mass.
  obtain ⟨A, hA, hμA, htail⟩ :=
    exists_setLIntegral_compl_lt hfin (ENNReal.ofReal_ne_zero_iff.mpr hε)
  refine ⟨A, hA, hμA, ?_⟩
  -- Convert back to the real integral under the restricted measure.
  have hAint : Integrable f (μ.restrict Aᶜ) := hf.integrableOn
  have htail' : ENNReal.ofReal (∫ x in Aᶜ, ‖f x‖ ∂μ) < ENNReal.ofReal ε := by
    rw [ofReal_integral_norm_eq_lintegral_enorm hAint]
    exact htail
  simpa only [Real.norm_eq_abs] using (ENNReal.ofReal_lt_ofReal_iff hε).mp htail'

/-- For an integrable real-valued function and a positive tolerance `ε`, there is a measurable
set of finite measure such that the absolute difference between its set integral and the total
integral is less than `ε`. -/
theorem Integrable.exists_abs_setIntegral_sub_lt
    {f : Ω → ℝ} (hf : Integrable f μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set Ω, MeasurableSet A ∧ μ A < ⊤ ∧
      |(∫ x in A, f x ∂μ) - ∫ x, f x ∂μ| < ε := by
  obtain ⟨A, hA, hμA, htail⟩ := hf.exists_setIntegral_abs_compl_lt hε
  refine ⟨A, hA, hμA, ?_⟩
  rw [abs_sub_comm, ← setIntegral_compl hA hf]
  have hnorm : |∫ x in Aᶜ, f x ∂μ| ≤ ∫ x in Aᶜ, |f x| ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ.restrict Aᶜ) f
  exact hnorm.trans_lt htail

end MeasureTheory

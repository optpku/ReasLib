/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/
module

public import Mathlib.Probability.Distributions.Gamma

/-!
# Positivity of unit-rate gamma variables

A unit-rate gamma measure with positive shape gives full mass to the positive
half-line. The proof uses the vanishing density on the nonpositive half-line.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 24.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace ProbabilityTheory

/-- A unit-rate Gamma variable of positive shape is almost surely strictly positive. -/
theorem ae_pos_gammaMeasure_unitRate (a : ℝ) (_ha : 0 < a) :
    ∀ᵐ x ∂ gammaMeasure a 1, 0 < x := by
  have hnonneg : ∀ᵐ x ∂ gammaMeasure a 1, 0 ≤ x := by
    rw [gammaMeasure, ae_withDensity_iff (by
      change Measurable (ENNReal.ofReal ∘ gammaPDFReal a 1)
      exact ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal a 1))]
    filter_upwards with x hx
    -- the Gamma density vanishes on the negative half-line.
    by_contra hx_neg
    exact hx (gammaPDF_of_neg (lt_of_not_ge hx_neg))
  have hsingleton : gammaMeasure a 1 ({0} : Set ℝ) = 0 := by
    -- Gamma laws are absolutely continuous with respect to Lebesgue measure.
    rw [gammaMeasure, withDensity_apply _ (measurableSet_singleton 0)]
    simp
  have hne_zero : ∀ᵐ x ∂ gammaMeasure a 1, x ≠ 0 := by
    rw [ae_iff]
    simpa using hsingleton
  -- combine nonnegativity with the fact that `0` is a null event.
  filter_upwards [hnonneg, hne_zero] with x hx_nonneg hx_ne
  exact lt_of_le_of_ne hx_nonneg (Ne.symm hx_ne)

end ProbabilityTheory

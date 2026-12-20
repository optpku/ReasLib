/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.PMF.Uniform
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Lower integrals with a finite uniform marginal

On a product whose first marginal is uniform on a nonempty finite set, the
lower integral over a restriction in the second coordinate is bounded above
by the uniform average of the lower integrals of the sections. The inequality
applies to arbitrary nonnegative extended-real functions and arbitrary
restricting sets.
-/

public section

open scoped BigOperators ENNReal

namespace MeasureTheory

/-- The lower integral on a product with a finite uniform first marginal,
restricted to an arbitrary event in the second coordinate, is at most the
uniform average of the lower integrals of its sections. -/
theorem setLIntegral_prod_uniformOfFinset_le
    {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    (s : Finset α) (hs : s.Nonempty) (μ : Measure β) [SFinite μ]
    (S : Set β) (g : α × β → ℝ≥0∞) :
    (∫⁻ z in Set.univ ×ˢ S, g z ∂(PMF.uniformOnFinset s hs).toMeasure.prod μ) ≤
      (∑ a ∈ s, ∫⁻ b in S, g (a, b) ∂μ) / s.card := by
  let p := PMF.uniformOnFinset s hs
  change (∫⁻ z in Set.univ ×ˢ S, g z ∂p.toMeasure.prod μ) ≤ _
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hrestrict : p.toMeasure.restrict (s : Set α) = p.toMeasure := by
    simpa only [p, PMF.support_uniformOnFinset] using p.restrict_toMeasure_support
  calc
    (∫⁻ z, g z ∂p.toMeasure.prod (μ.restrict S)) ≤
        ∫⁻ a, ∫⁻ b in S, g (a, b) ∂μ ∂p.toMeasure :=
      lintegral_prod_le g
    _ = ∫⁻ a in s, ∫⁻ b in S, g (a, b) ∂μ ∂p.toMeasure := by
      rw [hrestrict]
    _ = ∑ a ∈ s, (∫⁻ b in S, g (a, b) ∂μ) * (s.card : ℝ≥0∞)⁻¹ := by
      rw [lintegral_finset]
      apply Finset.sum_congr rfl
      intro a ha
      rw [p.toMeasure_apply_singleton a (measurableSet_singleton a)]
      rw [PMF.uniformOnFinset_apply_of_mem hs ha]
    _ = (∑ a ∈ s, ∫⁻ b in S, g (a, b) ∂μ) / s.card := by
      rw [div_eq_mul_inv, Finset.sum_mul]

end MeasureTheory

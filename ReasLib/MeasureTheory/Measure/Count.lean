/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Weighted counting measures

On a countable measurable space with measurable singletons, a density with respect
to counting measure assigns each set the sum of the weights of its points. Weights
with total sum one give a probability measure. On a finite space, the constant
unit density gives a finite measure.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {Ω : Type*} [MeasurableSpace Ω]

/-- On a countable measurable space with measurable singletons, counting measure with density
given by nonnegative weights assigns a set the sum of the weights over its points. -/
theorem count_withDensity_apply [MeasurableSingletonClass Ω] [Countable Ω]
    (p : Ω → NNReal) (A : Set Ω) :
    (count.withDensity fun ω ↦ (p ω : ℝ≥0∞)) A = ∑' ω : A, (p ω : ℝ≥0∞) := by
  have hA : A.Countable := Set.to_countable A
  rw [withDensity_apply _ hA.measurableSet, lintegral_countable _ hA]
  simp only [count_singleton, mul_one]

/-- On a measurable space with measurable singletons, nonnegative weights whose sum is one
give a probability measure when used as a density with respect to counting measure. -/
theorem isProbabilityMeasure_count_withDensity [MeasurableSingletonClass Ω]
    (p : Ω → NNReal) (hp : (∑' ω, (p ω : ℝ≥0∞)) = 1) :
    IsProbabilityMeasure (count.withDensity fun ω ↦ (p ω : ℝ≥0∞)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count]
  exact hp

/-- On a finite measurable space, counting measure with constant density one is finite. -/
instance isFiniteMeasure_count_withDensity_one [Finite Ω] :
    IsFiniteMeasure (count.withDensity fun _ : Ω ↦ (1 : ℝ≥0∞)) := by
  change IsFiniteMeasure ((count : Measure Ω).withDensity 1)
  rw [withDensity_one]
  exact count.isFiniteMeasure

end MeasureTheory.Measure

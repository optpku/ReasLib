/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.Convex.Basic

/-!
# Convexity of invariant probability measures

An invariant probability measure for a self-map has total mass one and is
preserved by the map. The set of these measures is convex over the extended
nonnegative reals. Pushforward preserves the weighted sum of invariant measures,
and weights summing to one preserve total mass.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

public section

open scoped ENNReal

namespace MeasureTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The set of `τ`-invariant probability measures on `Ω`, consisting of measures `μ`
for which `τ` is measure preserving from `μ` to itself and `μ` has total mass one. -/
@[expose] def invariantProbabilityMeasures (τ : Ω → Ω) : Set (Measure Ω) :=
  {μ | MeasurePreserving τ μ μ ∧ IsProbabilityMeasure μ}

/-- A measure belongs to the set of `τ`-invariant probability measures exactly when
`τ` is measure preserving for it and it is a probability measure. -/
theorem mem_invariantProbabilityMeasures_iff (τ : Ω → Ω) (μ : Measure Ω) :
    μ ∈ invariantProbabilityMeasures τ ↔ MeasurePreserving τ μ μ ∧ IsProbabilityMeasure μ :=
  Iff.rfl

/-- The set of `τ`-invariant probability measures is convex over `ℝ≥0∞`.
Pushforward preserves the convex combination, whose total mass is one. -/
theorem convex_invariantProbabilityMeasures (τ : Ω → Ω) :
    Convex ℝ≥0∞ (invariantProbabilityMeasures τ) := by
  rw [convex_iff_add_mem]
  intro μ hμ ν hν a b _ _ hab
  rcases (mem_invariantProbabilityMeasures_iff τ μ).1 hμ with ⟨hμτ, hμprob⟩
  rcases (mem_invariantProbabilityMeasures_iff τ ν).1 hν with ⟨hντ, hνprob⟩
  refine (mem_invariantProbabilityMeasures_iff τ _).2 ⟨?_, ?_⟩
  · exact (hμτ.smul_measure a).add_measure (hντ.smul_measure b)
  · rw [isProbabilityMeasure_iff, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
    simpa only [hμprob.measure_univ, hνprob.measure_univ, smul_eq_mul, mul_one] using hab

end MeasureTheory

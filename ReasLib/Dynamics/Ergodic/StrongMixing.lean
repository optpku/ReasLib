/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Strong mixing of a self-map

Strong mixing requires the probability of a measurable event intersected with
the `n`-fold preimage of another event to converge to the product of their
probabilities. The definition uses real-valued probabilities, and the module
proves the corresponding limit for extended nonnegative measures.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

@[expose] public section

open MeasureTheory Filter

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- A self-map is strongly mixing for a probability measure `P` if the real probabilities
of `A ∩ (τ^[n]) ⁻¹' B` converge to `P.real A * P.real B` for all measurable events `A` and `B`. -/
def IsStronglyMixing (τ : Ω → Ω) (P : Measure Ω) [IsProbabilityMeasure P] : Prop :=
  ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
    Tendsto
      (fun n : ℕ ↦ P.real (A ∩ (τ^[n]) ⁻¹' B))
      atTop
      (nhds (P.real A * P.real B))

-- Proof sketch: convert the `toReal`-valued convergence in `IsStronglyMixing` back to the
-- corresponding `ℝ≥0∞`-valued convergence using `ENNReal.tendsto_toReal_iff`; finiteness of all
-- terms comes from the probability-measure hypothesis.
/-- In a strongly mixing system, the measures of `A ∩ (τ^[n]) ⁻¹' B` converge to `P A * P B` for
measurable events `A` and `B`. -/
theorem isStronglyMixing_tendsto_measure_inter_preimage_iterate
    {τ : Ω → Ω} {P : Measure Ω} [IsProbabilityMeasure P] (hstrong : IsStronglyMixing τ P)
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun n : ℕ ↦ P (A ∩ (τ^[n]) ⁻¹' B)) atTop (nhds (P A * P B)) := by
  rw [← ENNReal.tendsto_toReal_iff
    (fun n ↦ measure_ne_top P (A ∩ (τ^[n]) ⁻¹' B))
    (ENNReal.mul_ne_top (measure_ne_top P A) (measure_ne_top P B))]
  simpa only [Measure.real, ENNReal.toReal_mul] using hstrong A B hA hB

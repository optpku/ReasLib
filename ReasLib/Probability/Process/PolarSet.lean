/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ReasLib.Probability.Process.HittingTime

/-!
# Polar sets for a process

A set is polar for a process and a family of starting laws if its
strictly positive hitting time is almost surely infinite under each
starting law. Equivalently, under each law almost every path avoids
the set at all positive times. When the infinite hitting-time event
is measurable, polarity says this event has probability one for
every starting point.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 25.
-/

public section

open MeasureTheory
open scoped NNReal

universe u v

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v}

/-- A set `A ⊆ E` is polar for the family of laws `P x` and the `E`-valued process `W` if, for
every starting point `x`, the strictly positive hitting time of `A` is almost surely infinite
under `P x`. -/
@[expose] def IsPolarFor (P : E → ProbabilityMeasure Ω) (W : NNReal → Ω → E) (A : Set E) : Prop :=
  ∀ x : E, ∀ᵐ ω ∂(P x : Measure Ω), strictHittingTime W A ω = ⊤

/-- A set is polar exactly when, under each starting law `P x`, almost every path avoids the
set at every strictly positive time. -/
theorem isPolarFor_iff
    (P : E → ProbabilityMeasure Ω) (W : NNReal → Ω → E) (A : Set E) :
    IsPolarFor P W A ↔
      ∀ x : E, ∀ᵐ ω ∂(P x : Measure Ω), ∀ t : NNReal, 0 < t → W t ω ∉ A := by
  constructor
  · intro h x
    filter_upwards [h x] with ω hω
    exact (strictHittingTime_eq_top_iff W A ω).1 hω
  · intro h x
    filter_upwards [h x] with ω hω
    exact (strictHittingTime_eq_top_iff W A ω).2 hω

/-- The empty set is polar for every family of starting laws and every state-valued process. -/
@[simp] theorem isPolarFor_empty
    (P : E → ProbabilityMeasure Ω) (W : NNReal → Ω → E) :
    IsPolarFor P W ∅ := by
  rw [isPolarFor_iff]
  intro x
  filter_upwards with ω t ht
  simp

/-- If the event of infinite strictly positive hitting time is measurable, a set is polar
exactly when that event has probability one under every starting law `P x`. -/
theorem isPolarFor_iff_prob_eq_one
    (P : E → ProbabilityMeasure Ω) (W : NNReal → Ω → E) (A : Set E)
    (hmeas : MeasurableSet {ω | strictHittingTime W A ω = ⊤}) :
    IsPolarFor P W A ↔
      ∀ x : E, (P x : Measure Ω) {ω | strictHittingTime W A ω = ⊤} = 1 := by
  constructor
  · intro h x
    exact (mem_ae_iff_prob_eq_one (μ := (P x : Measure Ω)) hmeas).1 (h x)
  · intro h x
    exact (mem_ae_iff_prob_eq_one (μ := (P x : Measure Ω)) hmeas).2 (h x)

end ProbabilityTheory

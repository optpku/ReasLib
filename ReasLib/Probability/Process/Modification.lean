/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Modifications and indistinguishability

Two processes are modifications if they agree almost surely at each
fixed time. Indistinguishability requires agreement at all times
outside a single measurable null set, and its bounded-time form
requires simultaneous agreement through a prescribed time. On a
countable time set, the union of the timewise disagreement sets has a
measurable null superset, so modifications are indistinguishable.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 21.
-/

public section

open MeasureTheory

noncomputable section

universe u v w

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω]
variable {I : Type v}
variable {E : Type w}

/-- Two stochastic processes are modifications, or versions, of each other
if for every time `t` the random variables `X t` and `Y t` agree almost surely. -/
abbrev AreModifications (μ : Measure Ω) (X Y : I → Ω → E) : Prop :=
  ∀ t : I, X t =ᵐ[μ] Y t

/-- Two stochastic processes are indistinguishable if there is a measurable
null set outside of which all time coordinates agree simultaneously. -/
@[expose]
def AreIndistinguishable (μ : Measure Ω) (X Y : I → Ω → E) : Prop :=
  ∃ N : Set Ω, MeasurableSet N ∧ μ N = 0 ∧ ∀ t : I, {ω | X t ω ≠ Y t ω} ⊆ N

/-- Two processes are indistinguishable up to `T` if there is one measurable null set
outside which they agree at every time `t ≤ T`. -/
@[expose, reducible]
def AreIndistinguishableUpTo [LE I] (μ : Measure Ω) (T : I) (X Y : I → Ω → E) : Prop :=
  ∃ N : Set Ω, MeasurableSet N ∧ μ N = 0 ∧
    ∀ ⦃t : I⦄, t ≤ T → {ω | X t ω ≠ Y t ω} ⊆ N

/-- Indistinguishable processes are modifications of one another. At each fixed time,
the disagreement set is contained in the common measurable null set and hence is null. -/
theorem areModifications_of_areIndistinguishable
    (μ : Measure Ω) (X Y : I → Ω → E) (hXY : AreIndistinguishable μ X Y) :
    AreModifications μ X Y := by
  rcases hXY with ⟨N, -, hN, hNsub⟩
  intro t
  rw [Filter.EventuallyEq, ae_iff]
  exact measure_mono_null (hNsub t) hN

/-- Modifications indexed by a countable type are indistinguishable. Their timewise
disagreement sets are contained in a single measurable null set. -/
theorem areIndistinguishable_of_modifications_of_countable
    (μ : Measure Ω) (X Y : I → Ω → E)
    (hXY : AreModifications μ X Y) [Countable I] :
    AreIndistinguishable μ X Y := by
  classical
  let N₀ : Set Ω := ⋃ t : I, {ω | X t ω ≠ Y t ω}
  -- Each single-time disagreement event is null, so the countable union is null.
  have hN₀_zero : μ N₀ = 0 := by
    refine measure_iUnion_null ?_
    intro t
    simpa [Filter.EventuallyEq, ae_iff] using hXY t
  -- Replace the raw union by a measurable null superset to match `AreIndistinguishable`.
  rcases exists_measurable_superset_of_null hN₀_zero with ⟨N, hN₀_subset, hN_meas, hN_zero⟩
  refine ⟨N, hN_meas, hN_zero, ?_⟩
  intro t ω hω
  exact hN₀_subset (Set.mem_iUnion.2 ⟨t, hω⟩)

end ProbabilityTheory

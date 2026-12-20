/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Invariant and quasi-invariant events

An invariant event is a measurable set equal to its preimage under the
transformation. Quasi-invariance requires this equality almost everywhere and
can also be expressed as almost-everywhere equality of the real indicator
functions. For an ergodic probability measure, a positive-probability
invariant event occurs almost surely.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

@[expose] public section

open scoped MeasureTheory

namespace MeasureTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- An event is invariant if it is measurable and its preimage under `τ`
is itself. -/
def IsInvariantEvent (τ : Ω → Ω) (A : Set Ω) : Prop :=
  MeasurableSet A ∧ τ ⁻¹' A = A

/-- An event is invariant exactly when it is measurable and its preimage equals itself. -/
@[simp] theorem isInvariantEvent_iff (τ : Ω → Ω) (A : Set Ω) :
    IsInvariantEvent τ A ↔ MeasurableSet A ∧ τ ⁻¹' A = A :=
  Iff.rfl

/-- An event is quasiinvariant if it agrees almost everywhere with its
preimage under `τ`. -/
def IsQuasiInvariantEvent (P : Measure Ω) (τ : Ω → Ω) (A : Set Ω) : Prop :=
  MeasurableSet A ∧ τ ⁻¹' A =ᵐ[P] A

/-- An event is quasiinvariant exactly when it is measurable and its preimage agrees with it
almost everywhere. -/
@[simp] theorem isQuasiInvariantEvent_iff (P : Measure Ω) (τ : Ω → Ω) (A : Set Ω) :
    IsQuasiInvariantEvent P τ A ↔ MeasurableSet A ∧ τ ⁻¹' A =ᵐ[P] A :=
  Iff.rfl

/-- An event is quasiinvariant exactly when it is measurable and its real-valued indicator
agrees almost everywhere with the indicator of its preimage. -/
-- Proof sketch: use `indicator_ae_eq_of_ae_eq_set` for the forward implication and recover the
-- set equality almost everywhere by evaluating the indicator functions.
theorem isQuasiInvariantEvent_iff_indicator_ae_eq (P : Measure Ω) (τ : Ω → Ω) (A : Set Ω) :
    IsQuasiInvariantEvent P τ A ↔
      MeasurableSet A ∧
        (τ ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] A.indicator (fun _ ↦ (1 : ℝ)) := by
  rw [IsQuasiInvariantEvent]
  constructor
  · rintro ⟨hA, hAeq⟩
    exact ⟨hA, _root_.indicator_ae_eq_of_ae_eq_set hAeq⟩
  · rintro ⟨hA, hIndicator⟩
    refine ⟨hA, hIndicator.mono ?_⟩
    intro x hx
    change (x ∈ τ ⁻¹' A) = (x ∈ A)
    change (τ ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) x = A.indicator (fun _ ↦ (1 : ℝ)) x at hx
    by_cases hxPre : x ∈ τ ⁻¹' A
    · by_cases hxA : x ∈ A
      · exact propext ⟨fun _ ↦ hxA, fun _ ↦ hxPre⟩
      · rw [Set.indicator_of_mem hxPre, Set.indicator_of_notMem hxA] at hx
        exact (one_ne_zero hx).elim
    · by_cases hxA : x ∈ A
      · rw [Set.indicator_of_notMem hxPre, Set.indicator_of_mem hxA] at hx
        exact (zero_ne_one hx).elim
      · exact propext ⟨fun h ↦ (hxPre h).elim, fun h ↦ (hxA h).elim⟩

end MeasureTheory

open Filter MeasureTheory

variable {Ω : Type u}

-- Proof sketch: a measurable invariant event for an ergodic map is almost empty or
-- almost full. On a probability space this equates positive probability with almost sure
-- occurrence.
/-- On a probability space, any measurable invariant event for an ergodic transformation has
positive probability if and only if it occurs almost surely. -/
theorem Ergodic.ae_mem_iff_measure_pos
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {τ : Ω → Ω}
    (hτ : Ergodic τ P) {A : Set Ω} (hInvariantEvent : IsInvariantEvent τ A) :
    (∀ᵐ ω ∂P, ω ∈ A) ↔ 0 < P A := by
  change MeasurableSet A ∧ τ ⁻¹' A = A at hInvariantEvent
  have hA : MeasurableSet A := hInvariantEvent.1
  have hτA : τ ⁻¹' A = A := hInvariantEvent.2
  constructor
  · intro hAae
    have hAuniv : A =ᵐ[P] Set.univ := by
      exact Filter.eventuallyEqSet_univ.mpr hAae
    have hPA : P A = 1 := by
      simpa using measure_congr hAuniv
    simp [hPA]
  · intro hPA
    rcases hτ.toPreErgodic.ae_empty_or_univ hA.nullMeasurableSet hτA.eventuallyEq with
      hAempty | hAuniv
    · have hPA0 : P A = 0 := by
        simpa using measure_congr hAempty
      simp [hPA0] at hPA
    · exact Filter.eventuallyEqSet_univ.mp hAuniv

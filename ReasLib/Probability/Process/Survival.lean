/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Process.HittingTime

/-!
# Survival events for discrete paths

The survival event through a finite horizon consists of paths whose first hit
of the complement of the target set occurs after the horizon. Equivalently,
every observation from the starting index through the horizon lies in the
target set. These events decrease as the horizon grows.

For a measurable target set, the event is null measurable when each observation
on the finite interval is almost everywhere measurable.
-/

public section

namespace ProbabilityTheory

/-- The event that a path starting at index `n` does not leave `X` by index `K`. -/
@[expose] def survivalEvent {Ω E : Type*}
    (path : ℕ → Ω → E) (X : Set E) (n K : ℕ) : Set Ω :=
  {ω | (K : WithTop ℕ) < MeasureTheory.hittingAfter path Xᶜ n ω}

/-- Survival from `n` through `K` is equivalent to membership in `X`
at every index in the closed interval from `n` to `K`. -/
theorem mem_survivalEvent {Ω E : Type*}
    (path : ℕ → Ω → E) (X : Set E) (n K : ℕ) (ω : Ω) :
    ω ∈ survivalEvent path X n K ↔ ∀ j ∈ Set.Icc n K, path j ω ∈ X := by
  have h_exit : MeasureTheory.hittingAfter path Xᶜ n ω ≤ (K : WithTop ℕ) ↔
      ∃ j ∈ Set.Icc n K, path j ω ∉ X :=
    MeasureTheory.hittingAfter_le_iff (u := path) (s := Xᶜ) (n := n) (i := K) (ω := ω)
  rw [survivalEvent, Set.mem_ofPred_eq, ← not_le]
  simpa using not_congr h_exit

/-- For a fixed starting index, survival events decrease as the final horizon increases. -/
theorem survivalEvent_antitone {Ω E : Type*}
    (path : ℕ → Ω → E) (X : Set E) (n : ℕ) :
    Antitone (survivalEvent path X n) := by
  intro j k hjk ω hω
  rw [mem_survivalEvent] at hω ⊢
  intro t ht
  exact hω t ⟨ht.1, ht.2.trans hjk⟩

/-- Survival through a finite interval is null measurable if the target set is
measurable and the observations on that interval are almost everywhere measurable. -/
theorem nullMeasurableSet_survivalEvent {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {μ : MeasureTheory.Measure Ω}
    (path : ℕ → Ω → E) (X : Set E) (hX : MeasurableSet X) (n K : ℕ)
    (hpath : ∀ j ∈ Set.Icc n K, AEMeasurable (path j) μ) :
    MeasureTheory.NullMeasurableSet (survivalEvent path X n K) μ := by
  have hsurvival : survivalEvent path X n K = (⋃ j ∈ Finset.Icc n K, path j ⁻¹' Xᶜ)ᶜ := by
    ext ω
    rw [mem_survivalEvent]
    simp
  rw [hsurvival]
  exact ((Finset.Icc n K).nullMeasurableSet_biUnion fun j hj ↦
    (hpath j (Finset.mem_Icc.mp hj)).nullMeasurableSet_preimage hX.compl).compl

end ProbabilityTheory

end

/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.CompleteLattice
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.OuterMeasure
public import Mathlib.MeasureTheory.Measure.Sum

/-!
# Null measurability and completion

A set is null-measurable for a measure if it is almost everywhere equal to
a measurable set. Equivalently, it is the union of a measurable set and
a null set. Such sets are Carathéodory measurable for the induced outer
measure.

The completion is the unique complete measure on the null-measurable
σ-algebra that agrees with the original measure on its measurable sets.

## References

* Terence Tao, *Analysis II* (2022), Chapter 7.
* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 1.
-/

set_option backward.isDefEq.respectTransparency false

namespace MeasureTheory.Measure

/-- If a measure is not complete, then there exists a measure-zero set that is not measurable. -/
public lemma exists_zeroMeasure_notMeasurableSet_of_not_isComplete
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (hIncomplete : ¬ μ.IsComplete) :
    ∃ E : Set α, μ E = 0 ∧ ¬ MeasurableSet E := by
  rw [MeasureTheory.Measure.isComplete_iff] at hIncomplete
  push Not at hIncomplete
  rcases hIncomplete with ⟨E, hE_zero, hE_not_meas⟩
  exact ⟨E, hE_zero, hE_not_meas⟩

/-- Any measure-zero set is Carathéodory measurable for the outer measure induced by the same
measure. -/
public lemma isCaratheodory_of_measure_eq_zero
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) {E : Set α}
    (hE_zero : μ E = 0) :
    μ.toOuterMeasure.IsCaratheodory E := by
  intro T
  simpa [MeasureTheory.Measure.toOuterMeasure_apply] using
    (measure_inter_add_sdiff₀ (μ := μ) T
      (MeasureTheory.NullMeasurableSet.of_null hE_zero)).symm

/-- A subset of a measure-zero set is Carathéodory measurable for the induced outer measure
and has measure zero. -/
public theorem isCaratheodory_and_measure_eq_zero_of_subset
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (A B : Set α) (hAB : A ⊆ B) (hBzero : μ B = 0) :
    μ.toOuterMeasure.IsCaratheodory A ∧ μ A = 0 := by
  have hAzero : μ A = 0 := MeasureTheory.measure_mono_null hAB hBzero
  exact ⟨isCaratheodory_of_measure_eq_zero μ hAzero, hAzero⟩

-- Rewrite the completed measure on the union as μ on that same set, then use additivity
-- for the union of a measurable set and a null set.
/-- The completion measure assigns to `A ∪ N` the same mass as `μ` assigns to the measurable part
`A` when `N` is `μ`-null. -/
public theorem completion_apply_union_null
    {α : Type*} [MeasurableSpace α] (μ : Measure α) {A N : Set α}
    (hA : MeasurableSet A) (hN : μ N = 0) :
    μ.completion (A ∪ N) = μ A := by
  rw [Measure.completion_apply]
  calc
    μ (A ∪ N) = μ A + μ N :=
      measure_union₀' hA.nullMeasurableSet (AEDisjoint.of_null_right hN)
    _ = μ A := by simp [hN]

end MeasureTheory.Measure

namespace MeasureTheory

/-- A set that is not almost-everywhere equal to any measurable set is not null measurable. -/
public lemma not_nullMeasurableSet_of_not_ae_eq_measurableSet
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) {E : Set α}
    (hNotAEEq :
      ∀ t : Set α, MeasurableSet t →
        ¬ (E =ᵐ[μ] t)) :
    ¬ MeasureTheory.NullMeasurableSet E μ := by
  intro hE_nullMeasurable
  rcases hE_nullMeasurable.exists_measurable_superset_ae_eq with ⟨t, _, ht_meas, ht_ae_eq⟩
  exact hNotAEEq t ht_meas ht_ae_eq.symm

/-- If a set has no measurable almost-everywhere representative, then a set that is not null
measurable exists. -/
public lemma exists_not_nullMeasurableSet_of_exists_not_ae_eq_measurableSet
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (hExists :
      ∃ E : Set α,
        ∀ t : Set α, MeasurableSet t →
          ¬ (E =ᵐ[μ] t)) :
    ∃ E : Set α,
      ¬ MeasureTheory.NullMeasurableSet E μ := by
  rcases hExists with ⟨E, hE⟩
  exact ⟨E, not_nullMeasurableSet_of_not_ae_eq_measurableSet μ hE⟩

-- Choose a measurable subset A of s that agrees with s almost everywhere. The difference
-- s \ A is null and its union with A is s. Conversely, null measurability is closed under
-- unions and holds for measurable sets and null sets.
/-- A set is measurable in the completion exactly when it is the union of an original measurable
set and a `μ`-null set. -/
public theorem nullMeasurableSet_iff_exists_measurable_union_null
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (s : Set α) :
    NullMeasurableSet s μ ↔ ∃ A N : Set α, MeasurableSet A ∧ μ N = 0 ∧ s = A ∪ N := by
  constructor
  · intro hs
    rcases hs.exists_measurable_subset_ae_eq with ⟨A, hAs, hA, hAe⟩
    refine ⟨A, s \ A, hA, ae_le_set.1 hAe.symm.le, ?_⟩
    exact (Set.union_sdiff_cancel hAs).symm
  · rintro ⟨A, N, hA, hN, rfl⟩
    exact hA.nullMeasurableSet.union_null hN

end MeasureTheory

namespace MeasureTheory.Measure

/-- A complete measure on the null-measurable space of `μ` that agrees with `μ` on
the original measurable sets equals `μ.completion`. Each set measurable in the completion
is a union of an original measurable set and a subset of a measurable `μ`-null set.
Agreement gives that subset measure zero for the extension, and completeness makes it
measurable there. -/
public theorem eq_completion_of_isComplete_of_apply_eq
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ν : Measure (NullMeasurableSpace α μ)} (hνc : ν.IsComplete)
    (hν : ∀ s : Set α, MeasurableSet s → ν s = μ s) : ν = μ.completion := by
  apply Measure.ext
  intro s hs
  rcases (nullMeasurableSet_iff_exists_measurable_union_null μ (show Set α from s)).1 hs with
    ⟨A, N, hA, hN, rfl⟩
  have hνN : ν N = 0 := by
    rcases exists_measurable_superset_of_null hN with ⟨T, hNT, hT, hT0⟩
    have hνT : ν T = 0 := (hν T hT).trans hT0
    exact measure_mono_null hNT hνT
  have hNm : MeasurableSet (α := NullMeasurableSpace α μ) N := hνc.out N hνN
  calc
    ν (A ∪ N) = ν A := by
      rw [measure_union₀ hNm.nullMeasurableSet (AEDisjoint.of_null_right hνN), hνN, add_zero]
    _ = μ A := hν A hA
    _ = μ.completion (A ∪ N) := (completion_apply_union_null μ hA hN).symm

/-- There is a unique complete measure on the null-measurable space of `μ` that agrees with
`μ` on every original measurable set. The measure is the canonical completion `μ.completion`. -/
public theorem existsUnique_isComplete_extension
    {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    ∃! ν : Measure (NullMeasurableSpace α μ),
      ν.IsComplete ∧ ∀ s : Set α, MeasurableSet s → ν s = μ s := by
  refine ⟨μ.completion, ?_, ?_⟩
  · exact ⟨inferInstance, fun s _ => μ.completion_apply s⟩
  · intro ν hν
    exact eq_completion_of_isComplete_of_apply_eq μ hν.1 hν.2

end MeasureTheory.Measure

public section

/-- A null-measurable set is Carathéodory measurable for the
associated outer measure. -/
lemma MeasureTheory.Measure.isCaratheodory_of_nullMeasurableSet
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) {E : Set α}
    (hE : MeasureTheory.NullMeasurableSet E μ) :
    μ.toOuterMeasure.IsCaratheodory E := by
  intro T
  simpa [MeasureTheory.Measure.toOuterMeasure_apply] using
    (measure_inter_add_sdiff₀ (μ := μ) T hE).symm

/-- For a complete measure, any non-measurable set cannot be
almost-everywhere equal to a measurable set. -/
lemma MeasureTheory.not_ae_eq_measurableSet_of_not_measurableSet
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) [μ.IsComplete] {E : Set α}
    (hE_not_measurable : ¬ MeasurableSet E) :
    ∀ t : Set α, MeasurableSet t → ¬ (E =ᵐ[μ] t) := by
  intro t ht_meas hEae
  have ht_null : MeasureTheory.NullMeasurableSet t μ := ht_meas.nullMeasurableSet
  have hE_null : MeasureTheory.NullMeasurableSet E μ := ht_null.congr hEae.symm
  exact hE_not_measurable hE_null.measurable_of_complete

/-- For a complete measure, existence of a non-measurable set
implies existence of a set not almost-everywhere equal to any measurable set. -/
lemma MeasureTheory.exists_not_ae_eq_measurableSet_of_exists_not_measurableSet
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) [μ.IsComplete]
    (hExists : ∃ E : Set α, ¬ MeasurableSet E) :
    ∃ E : Set α, ∀ t : Set α, MeasurableSet t → ¬ (E =ᵐ[μ] t) := by
  rcases hExists with ⟨E, hE_not_measurable⟩
  exact
    ⟨E,
      MeasureTheory.not_ae_eq_measurableSet_of_not_measurableSet
        (μ := μ) hE_not_measurable⟩

/-- A non-null-measurable set cannot be almost-everywhere equal to a
measurable set for the given measure. -/
lemma MeasureTheory.not_ae_eq_measurableSet_of_not_nullMeasurableSet
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) {E : Set α}
    (hE :
      ¬ MeasureTheory.NullMeasurableSet E μ) :
    ∀ t : Set α, MeasurableSet t →
      ¬ (E =ᵐ[μ] t) := by
  intro t ht_meas hEae
  have ht_null :
      MeasureTheory.NullMeasurableSet t μ :=
    ht_meas.nullMeasurableSet
  have hE_null :
      MeasureTheory.NullMeasurableSet E μ :=
    ht_null.congr hEae.symm
  exact hE hE_null

/-- For the given measure, being not almost-everywhere equal to any
measurable set is equivalent to failing null measurability. -/
lemma MeasureTheory.not_ae_eq_measurableSet_iff_not_nullMeasurableSet
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) {E : Set α} :
    (∀ t : Set α, MeasurableSet t →
      ¬ (E =ᵐ[μ] t)) ↔
      ¬ MeasureTheory.NullMeasurableSet E μ := by
  constructor
  · exact (MeasureTheory.not_nullMeasurableSet_of_not_ae_eq_measurableSet (μ := μ))
  · exact (MeasureTheory.not_ae_eq_measurableSet_of_not_nullMeasurableSet (μ := μ))

/-- Existential forms of the equivalence between lack of a measurable representative and failure of null measurability for the given
measure. -/
lemma MeasureTheory.exists_not_ae_eq_measurableSet_iff_exists_not_nullMeasurableSet
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)  :
    (∃ E : Set α,
      ∀ t : Set α, MeasurableSet t →
        ¬ (E =ᵐ[μ] t)) ↔
      (∃ E : Set α,
        ¬ MeasureTheory.NullMeasurableSet E μ) := by
  constructor
  · intro hExists
    rcases hExists with ⟨E, hE⟩
    exact
      ⟨E,
        ((MeasureTheory.not_ae_eq_measurableSet_iff_not_nullMeasurableSet (μ := μ)
          (E := E))).1 hE⟩
  · intro hExists
    rcases hExists with ⟨E, hE⟩
    exact
      ⟨E,
        ((MeasureTheory.not_ae_eq_measurableSet_iff_not_nullMeasurableSet (μ := μ)
          (E := E))).2 hE⟩

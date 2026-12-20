/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Topology.Defs.Filter

/-!
# Null sets and almost-everywhere statements

Every null set is contained in a measurable null set. Two measures have
the same almost-everywhere filter exactly when they are mutually
absolutely continuous. On a countable space, absolute continuity can
be checked on singletons.

The module also characterizes almost-everywhere pointwise convergence
by a measurable null exceptional set and shows that it can be checked
on the restrictions of the measure to a countable cover.
-/

@[expose] public section

namespace MeasureTheory.Measure

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The family of all sets of `μ`-measure zero, including subsets of measurable `μ`-null sets. -/
def nullSets (μ : Measure Ω) : Set (Set Ω) :=
  {N | μ N = 0}

/-- Membership in `μ.nullSets` is equivalent to having `μ`-measure zero. -/
theorem mem_nullSets {μ : Measure Ω} {N : Set Ω} :
    N ∈ μ.nullSets ↔ μ N = 0 :=
  Iff.rfl

/-- A set belongs to `μ.nullSets` exactly when it is contained in a measurable set of
`μ`-measure zero. -/
theorem mem_nullSets_iff_exists_measurable_superset {μ : Measure Ω} {N : Set Ω} :
    N ∈ μ.nullSets ↔ ∃ A : Set Ω, N ⊆ A ∧ MeasurableSet A ∧ μ A = 0 := by
  rw [mem_nullSets]
  exact MeasureTheory.exists_measurable_superset_iff_measure_eq_zero.symm

/-- Two measures induce the same almost-everywhere filter exactly when each is absolutely
continuous with respect to the other. -/
theorem ae_eq_iff_mutually_absolutelyContinuous {μ ν : Measure Ω} :
    ae μ = ae ν ↔ μ ≪ ν ∧ ν ≪ μ := by
  rw [le_antisymm_iff, ae_le_iff_absolutelyContinuous, ae_le_iff_absolutelyContinuous]

/-- On a countable measurable space, `μ` is absolutely continuous with respect to `ν`
if and only if every `ν`-null singleton is also `μ`-null. -/
theorem absolutelyContinuous_iff_forall_singleton [Countable Ω] {μ ν : Measure Ω} :
    μ ≪ ν ↔ ∀ x : Ω, ν {x} = 0 → μ {x} = 0 := by
  constructor
  · -- Any absolutely continuous measure sends every `ν`-null singleton to a `μ`-null singleton.
    intro h x hx
    exact h hx
  · -- On a countable space, nullity of a measurable set is equivalent to nullity of its atoms.
    intro h
    refine Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_
    rw [MeasureTheory.measure_null_iff_singleton (Set.to_countable s)] at hs0 ⊢
    intro x hx
    exact h x (hs0 x hx)

end MeasureTheory.Measure

namespace MeasureTheory

open Filter
open scoped Topology

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [TopologicalSpace E]

/-- A sequence of functions into a topological space converges pointwise almost everywhere
if and only if it converges at every point outside some measurable `μ`-null set. -/
theorem ae_tendsto_iff_exists_measurable_null
    (μ : Measure Ω) {fSeq : ℕ → Ω → E} {f : Ω → E} :
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 (f ω))) ↔
      ∃ N : Set Ω, MeasurableSet N ∧ μ N = 0 ∧
        ∀ ω ∈ Nᶜ, Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 (f ω)) := by
  let P : Ω → Prop := fun ω ↦ Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 (f ω))
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h_null : μ {ω | ¬ P ω} = 0 := by
      simpa [P] using (ae_iff.mp h)
    obtain ⟨N, h_subset, hN, hμN⟩ := exists_measurable_superset_of_null h_null
    refine ⟨N, hN, hμN, fun ω hω ↦ ?_⟩
    have hωN : ω ∉ N := by
      simpa using hω
    by_contra hP
    exact hωN (h_subset hP)
  · rcases h with ⟨N, hN, hμN, h_outside⟩
    have h_null : μ {ω | ¬ P ω} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) hμN
      by_contra hωN
      exact hω (h_outside ω (by simpa using hωN))
    simpa [P] using (ae_iff.mpr h_null)

/-- If the sets `A n` cover the whole space, then `f n` converges pointwise to `g`
`μ`-almost everywhere if and only if it does so almost everywhere for each restriction
`μ.restrict (A n)`. -/
theorem ae_tendsto_iff_forall_restrict_of_iUnion_eq_univ
    (μ : Measure Ω) (A : ℕ → Set Ω) {f : ℕ → Ω → E} {g : Ω → E}
    (hA_union : (⋃ n, A n) = Set.univ) :
    (∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) ↔
      ∀ n, ∀ᵐ x ∂μ.restrict (A n), Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
  let P : Ω → Prop := fun x ↦ Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))
  simpa only [P, hA_union, Measure.restrict_univ] using ae_restrict_iUnion_iff (μ := μ) A P

end MeasureTheory

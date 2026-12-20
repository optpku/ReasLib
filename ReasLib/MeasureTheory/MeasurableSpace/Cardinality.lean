/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.MeasurableSpace.Card
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.Real.Cardinality

/-!
# Nonmeasurable sets by cardinality

A countably generated sigma-algebra has at most continuum many measurable sets.
If the underlying space has cardinality at least the continuum, Cantor's theorem
then gives a subset outside the sigma-algebra. In particular, the real line has
a subset that is outside its Borel sigma-algebra.

## References

* Terence Tao, *Analysis II*, Section 7.3.
-/

namespace MeasurableSpace

open scoped Cardinal

/-- A countably generated measurable space of cardinality at least the continuum has a
nonmeasurable subset. -/
public theorem exists_notMeasurableSet_of_countablyGenerated
    (α : Type*) [MeasurableSpace α] [CountablyGenerated α] (hα : 𝔠 ≤ #α) :
    ∃ s : Set α, ¬ MeasurableSet s := by
  have hGenerators : #(countableGeneratingSet α) ≤ 𝔠 :=
    (countable_countableGeneratingSet (α := α)).le_aleph0.trans Cardinal.aleph0_le_continuum
  have hMeasurable : #{s : Set α // MeasurableSet s} ≤ 𝔠 := by
    rw [← generateFrom_countableGeneratingSet (α := α)]
    exact cardinal_measurableSet_le_continuum hGenerators
  by_contra h
  push Not at h
  have hSurjective : Function.Surjective (Subtype.val : {s : Set α // MeasurableSet s} → Set α) :=
    fun s ↦ ⟨⟨s, h s⟩, rfl⟩
  have hPowerset : #(Set α) ≤ 𝔠 :=
    (Cardinal.mk_le_of_surjective hSurjective).trans hMeasurable
  rw [Cardinal.mk_set] at hPowerset
  exact (not_le_of_gt (Cardinal.cantor #α)) (hPowerset.trans hα)

/-- By cardinality, there exists a subset of `ℝ` that is not measurable. -/
public lemma exists_notMeasurableSet_real :
    ∃ E : Set ℝ, ¬ MeasurableSet E := by
  by_contra hExists
  push Not at hExists
  have hCountable : Set.Countable (MeasurableSpace.countableGeneratingSet ℝ) :=
    MeasurableSpace.countable_countableGeneratingSet (α := ℝ)
  have hGeneratorCard :
      Cardinal.mk (MeasurableSpace.countableGeneratingSet ℝ) ≤ Cardinal.continuum := by
    exact hCountable.le_aleph0.trans Cardinal.aleph0_le_continuum
  have hMeasurableCard :
      Cardinal.mk { s : Set ℝ // MeasurableSet s } ≤ Cardinal.continuum := by
    rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := ℝ)]
    exact MeasurableSpace.cardinal_measurableSet_le_continuum
      (s := MeasurableSpace.countableGeneratingSet ℝ) hGeneratorCard
  have hSetToMeasurable :
      Cardinal.mk (Set ℝ) ≤ Cardinal.mk { s : Set ℝ // MeasurableSet s } := by
    refine Cardinal.mk_le_of_injective
      (f := fun s : Set ℝ => (⟨s, hExists s⟩ : { s : Set ℝ // MeasurableSet s })) ?_
    intro s t hst
    exact congrArg Subtype.val hst
  have hSetCardLeContinuum : Cardinal.mk (Set ℝ) ≤ Cardinal.continuum :=
    hSetToMeasurable.trans hMeasurableCard
  have hSetCardEq : Cardinal.mk (Set ℝ) = 2 ^ Cardinal.continuum := by
    calc
      Cardinal.mk (Set ℝ) = 2 ^ Cardinal.mk ℝ := Cardinal.mk_set (α := ℝ)
      _ = 2 ^ Cardinal.continuum := by rw [Cardinal.mk_real]
  have hContinuumLtSet : Cardinal.continuum < Cardinal.mk (Set ℝ) := by
    rw [hSetCardEq]
    exact Cardinal.cantor Cardinal.continuum
  exact (not_le_of_gt hContinuumLtSet) hSetCardLeContinuum

end MeasurableSpace

/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.MeasureTheory.MeasurableSpace.Card
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.Real.Cardinality

namespace MeasurableSpace

/-- By cardinality, there exists a subset of `ℝ` that is not measurable. -/
public lemma exists_notMeasurableSet_real :
    ∃ E : Set ℝ, ¬ MeasurableSet E := by
  by_contra hExists
  push_neg at hExists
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

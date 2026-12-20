/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Measures that vanish on singletons

The property of vanishing on singletons is preserved by pushforward along a
measurable embedding, whose fibers are subsingletons, and by multiplication by a
scalar in `ℝ≥0∞`. A measurable set of nonzero mass for such a measure is uncountable.
-/

public section

open MeasureTheory
open scoped ENNReal

/-- The pushforward of a measure that vanishes on singletons along a measurable embedding
also vanishes on singletons. -/
lemma MeasurableEmbedding.nullSingletonClass_map {α : Type*} {β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {e : α → β} (he : MeasurableEmbedding e) (ν : Measure α) [NullSingletonClass ν] :
    NullSingletonClass (ν.map e) where
  measure_singleton b := by
    -- A measurable embedding turns singleton fibers into subsingletons, so their measure stays `0`.
    rw [he.map_apply ν {b}]
    refine Set.Subsingleton.measure_zero ?_ ν
    intro x hx y hy
    have hx' : e x = b := by simpa using hx
    have hy' : e y = b := by simpa using hy
    exact he.injective (hx'.trans hy'.symm)

namespace MeasureTheory

universe u

variable {E : Type u} [MeasurableSpace E]
variable (μ : Measure E) [NullSingletonClass μ] {A : Set E}

/-- A measurable set of nonzero mass under a measure that vanishes on singletons is uncountable. -/
lemma not_countable_of_measure_ne_zero (_hA : MeasurableSet A) (hA0 : μ A ≠ 0) :
    ¬ Countable A := by
  -- A countable measurable set has zero mass under an atom-free measure.
  intro hcount
  exact hA0 (Set.Countable.measure_zero hcount μ)

/-- An extended nonnegative scalar multiple of a measure that vanishes on singletons
also vanishes on singletons. -/
instance Measure.instNullSingletonClassSMul {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [NullSingletonClass ν] (c : ℝ≥0∞) :
    NullSingletonClass (c • ν) := by
  refine ⟨fun x ↦ ?_⟩
  -- Singleton fibers still have zero mass after scalar multiplication.
  simp [Measure.smul_apply]

end MeasureTheory

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Trivial σ-algebras for a probability measure

`Measure.IsTrivialOn` expresses that each event measurable in a specified
σ-algebra has probability zero or one. The characterization lemma exposes
this condition directly for individual events.
-/

@[expose] public section

namespace MeasureTheory.Measure

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]

/-- A σ-algebra `I` is trivial with respect to a probability measure `P` if every
`I`-measurable event has `P`-measure zero or one. -/
def IsTrivialOn (P : Measure Ω) [IsProbabilityMeasure P] (I : MeasurableSpace Ω) : Prop :=
  ∀ A : Set Ω, MeasurableSet[I] A → P A = 0 ∨ P A = 1

/-- Triviality on `I` is equivalent to each `I`-measurable event having measure zero or one. -/
theorem isTrivialOn_iff (P : Measure Ω) [IsProbabilityMeasure P] (I : MeasurableSpace Ω) :
    IsTrivialOn (mΩ := mΩ) P I ↔ ∀ A : Set Ω, MeasurableSet[I] A → P A = 0 ∨ P A = 1 :=
  Iff.rfl

end MeasureTheory.Measure

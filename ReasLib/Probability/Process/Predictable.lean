/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Process.Predictable

/-!
# Discrete predictability with constant start

A process starts at a constant and is predictable in this sense if its value
at time `n + 1` is measurable for the filtration at time `n`. For a
second-countable metrizable Borel codomain, this implies strong predictability.
The constant real-valued process one is strongly predictable for every discrete
filtration.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 9.
-/

public section

open TopologicalSpace

namespace MeasureTheory

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]

/-- A discrete process is predictable (previsible) with constant start relative to a filtration
if its initial value is constant and each value at time `n + 1` is measurable with respect to the
previous σ-algebra `ℱ n`. -/
@[expose] def IsPredictableWithConstantStart (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → E) : Prop :=
  (∃ c : E, X 0 = fun _ ↦ c) ∧ ∀ n : ℕ, Measurable[ℱ n] (X (n + 1))

namespace IsPredictableWithConstantStart

variable {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → E}

/-- The time-zero slice of a predictable process with constant start is measurable
for the time-zero σ-algebra, since the slice is constant. -/
theorem measurable_zero (hX : IsPredictableWithConstantStart ℱ X) :
    Measurable[ℱ 0] (X 0) := by
  rcases hX.1 with ⟨c, h0⟩
  rw [h0]
  exact measurable_const

/-- The time-`n + 1` slice of a predictable process with constant start is measurable
for the time-`n` σ-algebra. -/
theorem measurable_add_one (hX : IsPredictableWithConstantStart ℱ X) (n : ℕ) :
    Measurable[ℱ n] (X (n + 1)) :=
  hX.2 n

/-- A predictable process with constant start and a second-countable metrizable Borel codomain
is strongly predictable. The measurable slices at time zero and the successor times are
strongly measurable for their respective filtration stages. -/
theorem isStronglyPredictable
    [TopologicalSpace E] [MetrizableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hX : IsPredictableWithConstantStart ℱ X) : IsStronglyPredictable ℱ X :=
  IsStronglyPredictable.of_measurable_add_one hX.measurable_zero.stronglyMeasurable
    (fun n ↦ (hX.measurable_add_one n).stronglyMeasurable)

end IsPredictableWithConstantStart

/-- The constant real-valued process `1` is strongly predictable for any discrete filtration. -/
lemma isStronglyPredictable_one {ℱ : Filtration ℕ mΩ} :
    IsStronglyPredictable ℱ (fun _ _ ↦ (1 : ℝ)) :=
  IsStronglyPredictable.of_measurable_add_one stronglyMeasurable_const
    (fun _ ↦ stronglyMeasurable_const)

end MeasureTheory

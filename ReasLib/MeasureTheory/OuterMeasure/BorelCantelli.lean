/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Borel–Cantelli for real-valued masses

For a finite measure, if the real-valued masses of a sequence of sets are
summable, almost every point belongs to only finitely many of those sets.
Finiteness lets the real-valued summability hypothesis be used in the
extended-nonnegative formulation of the first Borel–Cantelli lemma.
-/

public section

open Filter
open scoped ENNReal

namespace MeasureTheory

/-- For a finite measure, summability of the real masses of a sequence of sets implies
almost-sure eventual avoidance by the first Borel–Cantelli lemma. -/
theorem ae_eventually_notMem_of_summable_measureReal
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {s : ℕ → Set Ω} (hs : Summable (fun n : ℕ ↦ μ.real (s n))) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ s n := by
  have htsum : (∑' n : ℕ, μ (s n)) ≠ ∞ := by
    -- Each mass is finite, so converting it to a real number and back preserves it.
    simpa [Measure.real, ENNReal.ofReal_toReal, measure_ne_top] using hs.tsum_ofReal_ne_top
  exact ae_eventually_notMem htsum

end MeasureTheory

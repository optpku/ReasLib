module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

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

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

public section

open scoped MeasureTheory

namespace MeasureTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The nonnegative integral of a weight composed with a measurable natural-valued index is the
sum of the weights multiplied by the measures of the corresponding singleton fibers. -/
lemma lintegral_comp_nat_eq_tsum_measure_fibers (B : ℕ → Set Ω) (K : Ω → ℕ)
    (hKmeas : Measurable K) (hKfib : ∀ n : ℕ, Set.preimage K {n} = B n) (w : ℕ → ENNReal) :
    ∫⁻ x, w (K x) ∂μ = ∑' n, μ (B n) * w n := by
  -- First move the integral to the pushforward measure on `ℕ`, then expand it over singletons.
  erw [lintegral_comp measurable_from_nat hKmeas]
  rw [lintegral_countable']
  congr with n
  rw [Measure.map_apply hKmeas (by simp), hKfib n, mul_comm]

end MeasureTheory

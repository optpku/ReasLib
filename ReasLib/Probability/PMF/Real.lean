/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Real-valued probabilities from mass functions

For a probability mass function on a space with measurable singletons, the
real probability of an event is the sum of the real point masses over the
event. On the natural numbers the masses sum to one, the series restricted to
any event is summable, and finite events use the corresponding finite sum.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 4, for
  the lower-orthant application of the event-mass formula.
-/

public section

open scoped BigOperators

namespace PMF

/-- The real-valued singleton masses of a probability mass function sum to
`1`. -/
theorem tsum_toReal_eq_one (p : PMF ℕ) : ∑' k : ℕ, (p k).toReal = 1 := by
  -- Convert the `ENNReal` normalization of a `PMF` to the real-valued series used below.
  simpa [PMF.tsum_coe] using
    (ENNReal.tsum_toReal_eq (fun k => p.apply_ne_top k) :
      (∑' k : ℕ, p k).toReal = ∑' k : ℕ, (p k).toReal).symm

/-- For a probability mass function on a space with measurable singletons, the real probability
of a set is the sum of the real point masses in that set. -/
theorem toMeasure_toReal_eq_tsum_indicator {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (A : Set α) :
    (p.toMeasure A).toReal = ∑' k : α, A.indicator (fun j => (p j).toReal) k := by
  -- Rewrite the measure as the `ENNReal` sum over singletons and then pass to `toReal`.
  rw [PMF.toMeasure_apply_eq_tsum, ENNReal.tsum_toReal_eq]
  · refine tsum_congr ?_
    intro k
    by_cases hk : k ∈ A <;> simp [hk]
  · intro k
    by_cases hk : k ∈ A <;> simp [hk, p.apply_ne_top]

/-- The indicator-mass series of a set is summable because it is dominated
by the full mass series. -/
theorem summable_indicator_toReal (p : PMF ℕ) (A : Set ℕ) :
    Summable (fun k : ℕ => A.indicator (fun j => (p j).toReal) k) := by
  -- The indicator terms are nonnegative and bounded by the summable total-mass series.
  refine Summable.of_nonneg_of_le ?_ ?_ (ENNReal.summable_toReal p.tsum_coe_ne_top)
  · intro k
    by_cases hk : k ∈ A <;> simp [hk]
  · intro k
    by_cases hk : k ∈ A <;> simp [hk]

/-- The real probability of a finite set is the corresponding finite sum of
singleton masses. -/
theorem toMeasure_toReal_finset (p : PMF ℕ) (s : Finset ℕ) :
    ((p.toMeasure (s : Set ℕ)).toReal) = ∑ k ∈ s, (p k).toReal := by
  -- Convert the finite `ENNReal` mass formula to a real-valued finite sum.
  rw [p.toMeasure_apply_finset, ENNReal.toReal_sum (fun a _ha => p.apply_ne_top a)]

end PMF

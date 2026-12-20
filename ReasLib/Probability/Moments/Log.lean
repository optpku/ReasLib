/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# The logarithmic moment condition for offspring laws

For a probability mass function on the natural numbers, the Kesten–Stigum
moment condition is integrability of `k * max (log k) 0` under the associated
measure. A finite second moment of the identity variable implies this
condition.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 11.
-/

public section

open MeasureTheory

namespace PMF

/-- The Kesten–Stigum `x log⁺ x` moment condition for a law `p` on the natural numbers. -/
@[expose] def HasFiniteXLogXMoment (p : PMF ℕ) : Prop :=
  Integrable (fun k : ℕ ↦ (k : ℝ) * max (Real.log (k : ℝ)) 0) p.toMeasure

/-- A law on the natural numbers has finite `x log⁺ x` moment exactly when
`k ↦ k * max (log k) 0` is integrable under its associated measure. -/
theorem hasFiniteXLogXMoment_iff (p : PMF ℕ) :
    p.HasFiniteXLogXMoment ↔
      Integrable (fun k : ℕ ↦ (k : ℝ) * max (Real.log (k : ℝ)) 0) p.toMeasure :=
  Iff.rfl

/-- A square-integrable law on the natural numbers has finite `x log⁺ x` moment,
since `x log⁺ x ≤ x²` for nonnegative `x`. -/
theorem HasFiniteXLogXMoment.of_memLpTwo {p : PMF ℕ}
    (hmem : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 p.toMeasure) :
    p.HasFiniteXLogXMoment := by
  refine (hasFiniteXLogXMoment_iff p).2 (hmem.integrable_sq.mono' ?_ ?_)
  · exact (measurable_of_countable _).aestronglyMeasurable
  · filter_upwards with k
    have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hmax_le : max (Real.log (k : ℝ)) 0 ≤ (k : ℝ) :=
      max_le (Real.log_le_self hk_nonneg) hk_nonneg
    have hmul_nonneg : 0 ≤ (k : ℝ) * max (Real.log (k : ℝ)) 0 :=
      mul_nonneg hk_nonneg (le_max_right _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg hmul_nonneg, pow_two]
    exact mul_le_mul_of_nonneg_left hmax_le hk_nonneg

end PMF

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Martingale.Upcrossing
import ReasLib.Probability.Martingale.Basic

/-!
# Expected upcrossings of a submartingale

For a real discrete-time submartingale on a finite measure space, the expected
number of upcrossings of an interval is bounded by the increase in the expected
positive part above its lower endpoint, divided by the interval width. Taking
that positive part reduces the bound to upcrossings starting at level zero.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 11.
-/

open ProbabilityTheory
open scoped ProbabilityTheory

namespace MeasureTheory.Submartingale

universe u

variable {Ω : Type u} [MeasurableSpace Ω]
variable {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {μ : Measure Ω}

/-- For a real-valued discrete submartingale on a finite measure space and thresholds
`a < b`, the expected number of upcrossings before time `n` is bounded by the increase
in the expected positive part above `a` from time zero to time `n`, divided by `b - a`. -/
public theorem integral_upcrossingsBefore_le_pos_part_sub_div [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : Submartingale X ℱ μ) {a b : ℝ} (hab : a < b) (n : ℕ) :
    μ[upcrossingsBefore a b X n] ≤
      (μ[fun ω ↦ (X n ω - a)⁺] - μ[fun ω ↦ (X 0 ω - a)⁺]) / (b - a) := by
  -- The positive-part submartingale has the same crossing count at levels 0 and b - a.
  let Y : ℕ → Ω → ℝ := fun k ω ↦ (X k ω - a)⁺
  have hY : Submartingale Y ℱ μ := by
    change Submartingale ((X - fun _ _ ↦ a)⁺) ℱ μ
    exact hX.pos_sub_const a
  have hup : upcrossingsBefore 0 (b - a) Y n = upcrossingsBefore a b X n := by
    funext ω
    exact upcrossingsBefore_pos_eq hab
  have hmul :
      (b - a) * μ[upcrossingsBefore 0 (b - a) Y n] ≤
        μ[∑ k ∈ Finset.range n, upcrossingStrat 0 (b - a) Y n k * (Y (k + 1) - Y k)] := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg ?_ ((hY.sum_upcrossingStrat_mul 0 (b - a) n).integrable n) ?_
    · exact Filter.Eventually.of_forall fun ω ↦
        mul_nonneg (sub_nonneg.2 hab.le) (Nat.cast_nonneg (upcrossingsBefore 0 (b - a) Y n ω))
    · filter_upwards with ω
      have hω : 0 ≤ Y n ω := posPart_nonneg _
      simpa using mul_upcrossingsBefore_le hω (sub_pos.2 hab)
  -- The expected gain of the upcrossing strategy is at most
  -- the expected increment μ[Y n] - μ[Y 0].
  have hsum :
      μ[∑ k ∈ Finset.range n, upcrossingStrat 0 (b - a) Y n k * (Y (k + 1) - Y k)] ≤
        μ[Y n] - μ[Y 0] := hY.sum_mul_upcrossingStrat_le
  have hbound : (b - a) * μ[upcrossingsBefore a b X n] ≤ μ[Y n] - μ[Y 0] := by
    rw [← hup]
    exact hmul.trans hsum
  refine (le_div_iff₀ (sub_pos.2 hab)).2 ?_
  simpa [Y, mul_comm] using hbound

end MeasureTheory.Submartingale

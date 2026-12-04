/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Two-sided Chernoff bound

For a real random variable, the probability that its absolute value exceeds a
threshold is bounded by the sum of the upper-tail bounds for the variable and
its negative. With a nonnegative exponential parameter and both exponentials
integrable, this gives the common exponential factor times the sum of the two
moment-generating functions.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory

namespace ProbabilityTheory

universe u

variable {Ω : Type u} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Combine the upper tails of `X` and `-X` into a two-sided
exponential-Markov bound for `|X|`. -/
lemma measure_abs_ge_le_exp_mul_mgf_add_mgf_neg {X : Ω → ℝ} {ε t : ℝ}
    (ht : 0 ≤ t) (hXt : Integrable (fun ω ↦ Real.exp (t * X ω)) μ)
    (hXneg_t : Integrable (fun ω ↦ Real.exp (t * (-X ω))) μ) :
    μ.real {ω | ε ≤ |X ω|} ≤ Real.exp (-t * ε) * (mgf X μ t + mgf (-X) μ t) := by
  let A : Set Ω := {ω | ε ≤ X ω}
  let B : Set Ω := {ω | ε ≤ -X ω}
  have hsub : {ω | ε ≤ |X ω|} ⊆ A ∪ B := by
    intro ω hω
    by_cases hx : 0 ≤ X ω
    · left
      simpa [A, abs_of_nonneg hx, hx] using hω
    · right
      have hx' : X ω < 0 := lt_of_not_ge hx
      simpa [B, abs_of_neg hx', hx'.le] using hω
  have hA :
      μ.real A ≤ Real.exp (-t * ε) * mgf X μ t := by
    simpa [A] using measure_ge_le_exp_mul_mgf (X := X) (μ := μ) (t := t) ε ht hXt
  have hB :
      μ.real B ≤ Real.exp (-t * ε) * mgf (-X) μ t := by
    simpa [B] using measure_ge_le_exp_mul_mgf (X := -X) (μ := μ) (t := t) ε ht hXneg_t
  calc
    μ.real {ω | ε ≤ |X ω|} ≤ μ.real (A ∪ B) := MeasureTheory.measureReal_mono hsub
    _ ≤ μ.real A + μ.real B := MeasureTheory.measureReal_union_le A B
    _ ≤ Real.exp (-t * ε) * mgf X μ t + Real.exp (-t * ε) * mgf (-X) μ t := by
      gcongr
    _ = Real.exp (-t * ε) * (mgf X μ t + mgf (-X) μ t) := by ring

end ProbabilityTheory

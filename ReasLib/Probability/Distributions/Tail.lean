/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Tail criteria for stable domains of attraction

The absolute tail of a real probability law measures the event `|X| ≥ x`,
while the right tail measures `X ≥ x`. Regular variation is expressed by the
ratio of absolute tails at `c * x` and `x` tending to `c^(-α)` for every
positive `c`. A separate tail-balance condition asks for the right tail to
approach a limiting share of the absolute tail.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 16.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace MeasureTheory.ProbabilityMeasure

/-- The two-sided tail probability `P(|X| ≥ x)`, viewed as a real number. -/
def absTail (μ : ProbabilityMeasure ℝ) (x : ℝ) : ℝ :=
  ((μ : Measure ℝ) {y : ℝ | x ≤ |y|}).toReal

/-- The right-tail probability `P(X ≥ x)`, viewed as a real number. -/
def rightTail (μ : ProbabilityMeasure ℝ) (x : ℝ) : ℝ :=
  ((μ : Measure ℝ) (Set.Ici x)).toReal

/-- The absolute tail of `μ` satisfies the regular-variation criterion with index `α`
if, for every `c > 0`, the ratio of the tails at `c * x` and `x` tends to `c ^ (-α)`
as `x` tends to positive infinity. -/
def TailCriterion16_29 (μ : ProbabilityMeasure ℝ) (α : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c →
    Tendsto (fun x : ℝ ↦ absTail μ (c * x) / absTail μ x) atTop (𝓝 (c ^ (-α)))

/-- The positive-tail share has a finite limiting proportion if the ratio of the right tail
to the absolute tail tends to some real `p` as the threshold tends to positive infinity. -/
def PositiveTailShareCriterion16_30 (μ : ProbabilityMeasure ℝ) : Prop :=
  ∃ p : ℝ, Tendsto (fun x : ℝ ↦ rightTail μ x / absTail μ x) atTop (𝓝 p)

end MeasureTheory.ProbabilityMeasure

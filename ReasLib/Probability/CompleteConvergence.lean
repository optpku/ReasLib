/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.Notation
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import ReasLib.Probability.Independence.IID
public import ReasLib.Probability.Process.PartialSum

/-!
# The Baum–Katz criterion for complete convergence

`baumKatzSeries` expresses summability, for every positive threshold, of the
probabilities that the absolute sample mean exceeds the threshold, weighted
by `n^(γ - 2)`. `baumKatzMomentCondition` asks for a finite absolute moment
of order `γ` and mean zero. `baumKatzCriterion` packages the equivalence of
these conditions for an i.i.d. sequence with `γ > 1` as a proposition.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 5.
-/

@[expose] public section

open MeasureTheory
open scoped ProbabilityTheory

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

noncomputable section

/-- The Baum–Katz weighted complete-convergence condition for `X₁, X₂, …`: for every
`ε > 0`, the exceedance probabilities `P[|Sₙ| / n > ε]` weighted by `n^(γ - 2)` are
summable over the positive sample sizes `n`, where `Sₙ = X₁ + ⋯ + Xₙ`. -/
def baumKatzSeries (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (γ : ℝ) : Prop :=
  ∀ ⦃ε : ℝ⦄, 0 < ε →
    Summable fun n : ℕ ↦
      Real.rpow (((n + 1 : ℕ) : ℝ)) (γ - 2) *
        (P {ω | ε < |_root_.partialSum (fun k ↦ X (k + 1)) (n + 1) ω| / (n + 1 : ℝ)}).toReal

/-- The first positive-index coordinate `X 1` belongs to `Lᵖ(P)` for
`p = ENNReal.ofReal γ` and has expectation zero under `P`. -/
def baumKatzMomentCondition
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (γ : ℝ) : Prop :=
  MemLp (X 1) (ENNReal.ofReal γ) P ∧ P[X 1] = 0

/-- The Baum–Katz criterion is the proposition that if `γ > 1` and the real sequence
`X₁, X₂, …` is i.i.d. under `P`, its weighted complete-convergence series is summable
for every positive threshold if and only if `X₁` has finite `γ`th absolute moment and
mean zero. -/
def baumKatzCriterion
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (γ : ℝ) : Prop :=
  (1 < γ ∧ _root_.IsIID (fun n ↦ X (n + 1)) P) →
    (baumKatzSeries P X γ ↔ baumKatzMomentCondition P X γ)

end

end ProbabilityTheory

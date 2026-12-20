/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.PartialSum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Moments.Variance

/-!
# Rademacher–Menshov sharpness

`RademacherMenshovSharpness` states a sharpness claim for the logarithmic
weight in the normalization criterion for partial sums. If the log-squared
weighted inverse-square series of a nondecreasing normalizer diverges,
the proposition asks for a law on real sequences with pairwise independent,
centered, unit-variance coordinates whose normalized absolute partial
sums have infinite limsup almost surely.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 5.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ProbabilityTheory Topology

namespace ProbabilityTheory

/-- The Rademacher–Menshov sharpness proposition asserts that every nondecreasing nonnegative
normalizing sequence with divergent log-square weighted inverse-square series admits a probability
measure on real sequences whose coordinates are pairwise independent, centered, square-integrable,
and of unit variance. The absolute partial sums divided by the normalizers have almost-sure
`EReal` limsup `⊤`. -/
def RademacherMenshovSharpness : Prop :=
  ∀ a : ℕ → NNReal, Monotone a →
    ¬ Summable (fun n : ℕ ↦ ((Real.log (n + 1)) ^ 2) * (((a n : ℝ) ^ (2 : ℕ))⁻¹)) →
      ∃ P : ProbabilityMeasure (ℕ → ℝ),
        Pairwise (fun i j ↦ IndepFun (_root_.coordinateProcess i) (_root_.coordinateProcess j) P.toMeasure) ∧
        (∀ n, MemLp (_root_.coordinateProcess n) 2 P.toMeasure) ∧
        (∀ n, P.toMeasure[_root_.coordinateProcess n] = 0) ∧
        (∀ n, Var[_root_.coordinateProcess n; P.toMeasure] = 1) ∧
        ∀ᵐ ω ∂P.toMeasure,
          limsup
            (fun n : ℕ ↦
              (((|_root_.partialSum _root_.coordinateProcess (n + 1) ω| / (a n : ℝ)) : ℝ) : EReal))
            atTop = ⊤

end ProbabilityTheory

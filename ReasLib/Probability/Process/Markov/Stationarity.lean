/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Invariance
public import ReasLib.Probability.Kernel.MarkovSemigroup
public import ReasLib.Probability.Process.Markov.GeneratorMatrix
public import ReasLib.Probability.Process.Markov.QMatrix

/-!
# Stationarity and Q-matrix balance

The conditional balance criterion states that invariance of a
probability measure at every time is equivalent to a zero weighted
sum in each column of the generator. The weights are the singleton
masses of the probability measure. The module defines this criterion
for a Markov semigroup with a singleton Q-matrix generator and gives
its unfolded form.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 17.
-/

public section

open MeasureTheory

universe u

namespace ProbabilityTheory

variable {E : Type u} [MeasurableSpace E]

/-- The conditional stationarity criterion for a continuous-time kernel family `κ`, a real matrix
`q`, and a probability measure `π`. If `κ` is a Markov semigroup and `q` is a Q-matrix giving
its singleton right derivatives at time zero, the criterion asserts that invariance of `π` at every
time is equivalent to each column of `q` having sum zero when weighted by the singleton masses
`π({x})` of its row states. -/
@[expose] def InvariantIffQMatrixBalance
    (κ : NNReal → Kernel E E) (q : E → E → ℝ) (π : ProbabilityMeasure E) : Prop :=
  IsMarkovSemigroup κ →
    IsQMatrix q →
      HasSingletonGeneratorMatrix κ q →
        ((∀ t : NNReal, Kernel.Invariant (κ t) (π : Measure E)) ↔
          ∀ y : E, HasSum (fun x : E ↦ (π : Measure E).real ({x} : Set E) * q x y) 0)

/-- The conditional stationarity criterion unfolds to the equivalence between invariance at all
times and convergence to zero of each probability-weighted generator column, under the Markov
semigroup, Q-matrix, and singleton generator hypotheses. -/
theorem invariantIffQMatrixBalance_iff
    (κ : NNReal → Kernel E E) (q : E → E → ℝ) (π : ProbabilityMeasure E) :
    InvariantIffQMatrixBalance κ q π ↔
      (IsMarkovSemigroup κ →
        IsQMatrix q →
          HasSingletonGeneratorMatrix κ q →
            ((∀ t : NNReal, Kernel.Invariant (κ t) (π : Measure E)) ↔
              ∀ y : E, HasSum (fun x : E ↦ (π : Measure E).real ({x} : Set E) * q x y) 0)) :=
  Iff.rfl

end ProbabilityTheory

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ReasLib.Probability.Kernel.Matrix
public import ReasLib.Probability.TransitionMatrix

/-!
# Transition entropy of finite Markov chains

`transitionEntropy` sums the entropies of the rows of a finite stochastic
matrix, weighted by the singleton masses of a probability measure. For an
invariant probability measure, this weighted one-step quantity defines
`stationaryMarkovEntropyFormula`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace ProbabilityTheory

universe u

variable {E : Type u} [MeasurableSpace E]

/-- The weighted transition entropy of a finite matrix `p` and probability law `π` is the
negative sum over pairs `(x, y)` of the singleton mass of `x` times `p x y` times
its natural logarithm. The sum uses real conversions of the masses and entries and
is then viewed in `EReal`. -/
noncomputable def transitionEntropy
    [Fintype E] (π : ProbabilityMeasure E) (p : E → E → ℝ≥0∞) : EReal :=
  ((-∑ z : E × E,
      ((π : Measure E) ({z.1} : Set E)).toReal * (p z.1 z.2).toReal *
        Real.log ((p z.1 z.2).toReal) : ℝ) : EReal)

variable [DiscreteMeasurableSpace E]

/-- For a finite stochastic matrix `p` and an initial probability law `π` invariant
under its discrete matrix kernel, the stationary Markov entropy formula is the
one-step transition entropy weighted by `π`. -/
noncomputable def stationaryMarkovEntropyFormula
    [Fintype E] (π : ProbabilityMeasure E) (p : E → E → ℝ≥0∞) (_hp : IsStochasticMatrix p)
    (_hπ : Kernel.Invariant (discreteMatrixKernel p) (π : Measure E)) : EReal :=
  transitionEntropy (E := E) π p

/-- The stationary Markov entropy formula for a finite stochastic matrix and an
invariant probability law unfolds to their weighted transition entropy. -/
theorem stationaryMarkovEntropyFormula_eq_transitionEntropy
    [Fintype E] (π : ProbabilityMeasure E) (p : E → E → ℝ≥0∞) (hp : IsStochasticMatrix p)
    (hπ : Kernel.Invariant (discreteMatrixKernel p) (π : Measure E)) :
    stationaryMarkovEntropyFormula (E := E) π p hp hπ =
      transitionEntropy (E := E) π p := by
  rfl

end ProbabilityTheory

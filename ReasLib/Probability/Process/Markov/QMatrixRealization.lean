/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Markov.GeneratorMatrix
public import ReasLib.Probability.Process.Markov.QMatrix
public import ReasLib.Probability.Process.Markov.SemigroupPath

/-!
# Markov process realizations for bounded Q-matrices

A given Markov semigroup on a standard Borel state space admits a
process realization at nonnegative real times if its singleton generator
is a Q-matrix with uniformly bounded diagonal. The result applies the
ordered-time realization theorem to the given semigroup.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 17.
-/

public section

open MeasureTheory

universe u v

namespace ProbabilityTheory

/-- If a Markov semigroup on a standard Borel space has singleton generator matrix `q`
with uniformly bounded absolute diagonal and `q` is a Q-matrix, its restriction to the
top additive submonoid of nonnegative real times admits a Markov process realization.
The sample space may be taken in any universe. -/
theorem exists_markovProcessRealization_of_bounded_qMatrix
    {E : Type u} [MeasurableSpace E] [StandardBorelSpace E]
    (q : E → E → ℝ) (hq : IsQMatrix q)
    (hbounded : ∃ lam : NNReal, ∀ x : E, |q x x| ≤ (lam : ℝ))
    (κ : NNReal → Kernel E E) [IsMarkovSemigroup κ]
    (hκq : HasSingletonGeneratorMatrix κ q) :
    ∃ (Ω : Type v), ∃ _ : MeasurableSpace Ω,
      ∃ X : (⊤ : AddSubmonoid NNReal) → Ω → E,
        ∃ P : E → ProbabilityMeasure Ω,
          IsMarkovProcessRealization (Kernel.restrictTime κ ⊤) P X :=
  exists_markovProcessRealization_of_orderedDifferences
    ⊤ (Kernel.restrictTime κ ⊤) (fun {_ _} _ ↦ trivial)

end ProbabilityTheory

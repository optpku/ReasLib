module

public import ReasLib.Probability.Process.Markov.GeneratorMatrix
public import ReasLib.Probability.Process.Markov.QMatrix
public import ReasLib.Probability.Process.Markov.SemigroupPath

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

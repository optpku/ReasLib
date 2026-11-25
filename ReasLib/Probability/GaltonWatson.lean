module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

public section

open MeasureTheory

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- A process `Z` is a Galton--Watson process, or branching process, with offspring distribution
`p` under `μ` if it starts from one ancestor and each next population is pointwise the sum of the
offspring counts of the current population. The offspring array is jointly independent under `μ`,
and every entry has law `p.toMeasure` under `μ`. -/
@[expose] def IsGaltonWatsonProcess (Z : ℕ → Ω → ℕ) (μ : Measure Ω) (p : PMF ℕ) : Prop :=
  ∃ offspring : ℕ → ℕ → Ω → ℕ,
    (∀ ω, Z 0 ω = 1) ∧
    (∀ n ω, Z (n + 1) ω = Finset.sum (Finset.range (Z n ω)) (fun i ↦ offspring n i ω)) ∧
    iIndepFun (fun ij : ℕ × ℕ ↦ offspring ij.1 ij.2) μ ∧
    ∀ n i, HasLaw (offspring n i) p.toMeasure μ

namespace IsGaltonWatsonProcess

variable {Z : ℕ → Ω → ℕ} {μ : Measure Ω} {p : PMF ℕ}

/-- A Galton--Watson process starts with a single ancestor at every sample point. -/
theorem initial (hZ : IsGaltonWatsonProcess Z μ p) : ∀ ω, Z 0 ω = 1 := by
  rcases hZ with ⟨_, hinitial, _, _, _⟩
  exact hinitial

/-- A Galton--Watson process under `μ` satisfies the branching recursion at every sample point
for a jointly independent offspring array whose entries all have law `p.toMeasure` under `μ`. -/
theorem exists_offspring (hZ : IsGaltonWatsonProcess Z μ p) :
    ∃ offspring : ℕ → ℕ → Ω → ℕ,
      (∀ n ω, Z (n + 1) ω = Finset.sum (Finset.range (Z n ω)) (fun i ↦ offspring n i ω)) ∧
      iIndepFun (fun ij : ℕ × ℕ ↦ offspring ij.1 ij.2) μ ∧
      ∀ n i, HasLaw (offspring n i) p.toMeasure μ := by
  rcases hZ with ⟨offspring, _, hrecursion, hoffspring_indep, hoffspring_hasLaw⟩
  exact ⟨offspring, hrecursion, hoffspring_indep, hoffspring_hasLaw⟩

end IsGaltonWatsonProcess

end ProbabilityTheory

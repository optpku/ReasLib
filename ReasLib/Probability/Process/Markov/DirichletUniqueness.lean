/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.DirichletUniqueness
public import ReasLib.Probability.Kernel.Matrix
public import ReasLib.Probability.Process.Markov.Irreducibility

/-!
# Uniqueness of the Dirichlet problem for a Markov chain

For an irreducible discrete-time Markov chain given by a transition
matrix, two real functions harmonic off a nonempty boundary with finite
complement agree everywhere if their boundary values agree. In
particular, a solution of the Dirichlet problem with prescribed boundary
values is unique whenever it exists.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 19.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

universe u v

variable {E : Type u} [MeasurableSpace E] [DiscreteMeasurableSpace E]
variable {Ω : Type v} [MeasurableSpace Ω]
variable {p : E → E → ℝ≥0∞} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
variable [hReal : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
variable {A : Set E}

/-- For an irreducible discrete-time Markov chain realizing the powers of the kernel of `p`,
two real-valued functions harmonic outside a nonempty boundary `A` with finite complement
are equal everywhere if they agree on `A`. -/
theorem IsHarmonicOutside.eq_of_eqOn_of_irreducibleMarkovChain
    {f₁ f₂ : E → ℝ}
    (hirr : IsIrreducibleMarkovChain P X)
    (hA_nonempty : A.Nonempty) (hA_finite : Aᶜ.Finite)
    (hf₁ : IsHarmonicOutside (discreteMatrixKernel p) A f₁)
    (hf₂ : IsHarmonicOutside (discreteMatrixKernel p) A f₂)
    (h_eq : Set.EqOn f₁ f₂ A) :
    f₁ = f₂ := by
  have hMarkov : IsMarkovKernel (discreteMatrixKernel p) := by
    simpa only [pow_one] using hReal.semigroup.isMarkovKernel 1
  exact @IsHarmonicOutside.eq_of_eqOn_of_irreducible E _ _
    (hirr.countable (κ := discreteMatrixKernel p)) _ _ _ _ hf₁ hMarkov
    (hirr.isCountIrreducible (κ := discreteMatrixKernel p)) hA_nonempty hA_finite hf₂ h_eq

/-- For a matrix kernel with an irreducible Markov chain realizing its powers, two solutions
of the Dirichlet problem for `p - I` with the same datum on a nonempty boundary of finite
complement coincide on the whole state space. -/
theorem SolvesDirichletProblem.eq_of_irreducibleMarkovChain
    {g f₁ f₂ : E → ℝ}
    (hirr : IsIrreducibleMarkovChain P X)
    (hA_nonempty : A.Nonempty) (hA_finite : Aᶜ.Finite)
    (hf₁ : SolvesDirichletProblem (discreteMatrixKernel p) A g f₁)
    (hf₂ : SolvesDirichletProblem (discreteMatrixKernel p) A g f₂) :
    f₁ = f₂ := by
  rcases (solvesDirichletProblem_iff (discreteMatrixKernel p) A g f₁).1 hf₁ with ⟨hf₁harm, hf₁eq⟩
  rcases (solvesDirichletProblem_iff (discreteMatrixKernel p) A g f₂).1 hf₂ with ⟨hf₂harm, hf₂eq⟩
  exact IsHarmonicOutside.eq_of_eqOn_of_irreducibleMarkovChain
    (p := p) hirr hA_nonempty hA_finite hf₁harm hf₂harm
    (fun _ hx ↦ (hf₁eq hx).trans (hf₂eq hx).symm)

end ProbabilityTheory

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Markov.ReturnCycle
public import ReasLib.Probability.Process.Markov.InvariantUniqueness

/-!
# Invariant distributions and positive recurrence

An irreducible discrete Markov chain on a nonempty state space is
positive recurrent exactly when it has an invariant probability
distribution. That distribution is unique and gives each state
positive mass equal to the reciprocal of its expected first positive
return time. In particular, the existence of an invariant probability
distribution implies recurrence for such a chain.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 17 and 20.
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

/-- An irreducible discrete Markov chain with transition matrix `p` on a nonempty state space
is positive recurrent exactly when `discreteMatrixKernel p` admits an invariant probability
distribution. -/
theorem isPositiveRecurrentMarkovChain_iff_invariantDistributions_ne_empty
    [Nonempty E] (hirr : IsIrreducibleMarkovChain P X) :
    IsPositiveRecurrentMarkovChain P X ↔ invariantDistributions (discreteMatrixKernel p) ≠ ∅ := by
  have : Countable E := hirr.countable (κ := discreteMatrixKernel p)
  constructor
  · intro hX
    obtain ⟨x⟩ := ‹Nonempty E›
    refine Set.nonempty_iff_ne_empty.1 ⟨positiveRecurrentInvariantDistribution
      (κ := fun n : ℕ ↦ discreteMatrixKernel p ^ n) x (hX x), ?_⟩
    apply (mem_invariantDistributions_iff (discreteMatrixKernel p) _).2
    simpa only [pow_one] using
      positiveRecurrentChain_invariantDistribution
        (κ := fun n : ℕ ↦ discreteMatrixKernel p ^ n) hX x
  · intro hI x
    obtain ⟨π, hπmem⟩ := Set.nonempty_iff_ne_empty.2 hI
    have hπ := (mem_invariantDistributions_iff (discreteMatrixKernel p) π).1 hπmem
    have hMarkov : IsMarkovKernel (discreteMatrixKernel p) := by
      simpa only [pow_one] using hReal.semigroup.isMarkovKernel 1
    have hIrr := hirr.isCountIrreducible (κ := discreteMatrixKernel p)
    exact posRecurrent_of_invariantMass_pos (κ := fun n : ℕ ↦ discreteMatrixKernel p ^ n)
      (by simpa only [pow_one] using hπ)
      (@Kernel.Invariant.apply_singleton_pos E _ _ (discreteMatrixKernel p) hMarkov hIrr π hπ x)

/-- If an irreducible discrete Markov chain admits an invariant probability distribution `π`,
then `π` is the unique element of its invariant-distribution set. -/
theorem invariantDistributions_eq_singleton_of_mem
    (hirr : IsIrreducibleMarkovChain P X) {π : ProbabilityMeasure E}
    (hπ : π ∈ invariantDistributions (discreteMatrixKernel p)) :
    invariantDistributions (discreteMatrixKernel p) = {π} := by
  have hMarkov : IsMarkovKernel (discreteMatrixKernel p) := by
    simpa only [pow_one] using hReal.semigroup.isMarkovKernel 1
  have hIrr := hirr.isCountIrreducible (κ := discreteMatrixKernel p)
  exact (@invariantDistributions_subsingleton_of_irreducible E _ _
    (discreteMatrixKernel p) hMarkov hIrr).eq_singleton_of_mem hπ

/-- For an invariant probability distribution `π` of an irreducible discrete Markov chain,
the singleton mass at `x` is the reciprocal of the expected first positive return time to
`x`, with both sides evaluated in `ℝ≥0∞`. -/
theorem invariantDistribution_apply_singleton_eq_one_div_expectedFirstReturnTime
    (hirr : IsIrreducibleMarkovChain P X) {π : ProbabilityMeasure E}
    (hπ : Kernel.Invariant (discreteMatrixKernel p) (π : Measure E)) (x : E) :
    (π {x} : ℝ≥0∞) = 1 / expectedFirstReturnTime P X x := by
  have : Countable E := hirr.countable (κ := discreteMatrixKernel p)
  have hMarkov : IsMarkovKernel (discreteMatrixKernel p) := by
    simpa only [pow_one] using hReal.semigroup.isMarkovKernel 1
  have hIrr := hirr.isCountIrreducible (κ := discreteMatrixKernel p)
  have hmass :=
    @Kernel.Invariant.apply_singleton_pos E _ _ (discreteMatrixKernel p) hMarkov hIrr π hπ x
  have hx : IsPositiveRecurrentState P X x :=
    posRecurrent_of_invariantMass_pos (κ := fun n : ℕ ↦ discreteMatrixKernel p ^ n)
      (by simpa only [pow_one] using hπ) hmass
  let μ := positiveRecurrentInvariantDistribution (κ := fun n : ℕ ↦ discreteMatrixKernel p ^ n) x hx
  have hμ : Kernel.Invariant (discreteMatrixKernel p) (μ : Measure E) := by
    simpa only [pow_one, μ] using
      positiveRecurrentInvariantDistribution_invariant
        (κ := fun n : ℕ ↦ discreteMatrixKernel p ^ n) x hx
  have hEq : π = μ :=
    @eq_of_isInvariantDistribution_of_irreducible E _ _ (discreteMatrixKernel p) hMarkov hIrr
      π μ hπ hμ
  rw [hEq]
  exact positiveRecurrentInvariantDistribution_apply_singleton_self
    (κ := fun n : ℕ ↦ discreteMatrixKernel p ^ n) x hx

/-- An invariant probability distribution of an irreducible discrete Markov chain assigns
strictly positive mass to every singleton. -/
theorem invariantDistribution_apply_singleton_pos
    (hirr : IsIrreducibleMarkovChain P X) {π : ProbabilityMeasure E}
    (hπ : Kernel.Invariant (discreteMatrixKernel p) (π : Measure E)) (x : E) :
    0 < π {x} := by
  have hMarkov : IsMarkovKernel (discreteMatrixKernel p) := by
    simpa only [pow_one] using hReal.semigroup.isMarkovKernel 1
  have hIrr := hirr.isCountIrreducible (κ := discreteMatrixKernel p)
  apply ENNReal.coe_pos.1
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact @Kernel.Invariant.apply_singleton_pos E _ _ (discreteMatrixKernel p) hMarkov hIrr π hπ x

/-- An irreducible realization with an invariant probability distribution is recurrent. -/
lemma recurrent_of_irreducible_invariantDistribution
    (hirr : IsIrreducibleMarkovChain P X)
    {π : ProbabilityMeasure E}
    (hπ : Kernel.Invariant (discreteMatrixKernel p) (π : Measure E)) :
    IsRecurrentMarkovChain P X := by
  have : Nonempty E := π.nonempty
  have hpos : IsPositiveRecurrentMarkovChain P X :=
    (isPositiveRecurrentMarkovChain_iff_invariantDistributions_ne_empty (p := p) hirr).2
      (Set.nonempty_iff_ne_empty.1
        ⟨π, (mem_invariantDistributions_iff (discreteMatrixKernel p) π).2 hπ⟩)
  exact fun x ↦ positiveRecurrentState_isRecurrentState
    (κ := fun n : ℕ ↦ discreteMatrixKernel p ^ n) x (hpos x)

end ProbabilityTheory

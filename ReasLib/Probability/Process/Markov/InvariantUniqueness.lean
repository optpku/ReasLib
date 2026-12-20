/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.InvariantDistributions
import ReasLib.Probability.Process.Markov.PathLaw
import ReasLib.Probability.Process.Markov.ReturnCycle

/-!
# Uniqueness of invariant probabilities

A discrete Markov kernel irreducible with respect to counting measure has
at most one invariant probability distribution. An invariant probability
charges every state and yields recurrence of the canonical path chain.
Comparing the invariant measures by return cycles shows that they are
proportional, and their unit total mass fixes the constant.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

universe u

variable {E : Type u} [MeasurableSpace E]

/-- Proportional probability measures coincide because both have total mass one. -/
private theorem probabilityMeasure_eq_of_measure_eq_smul
    {μ ν : ProbabilityMeasure E} {c : ℝ≥0∞}
    (hν : (ν : Measure E) = c • (μ : Measure E)) : ν = μ := by
  have hc : (1 : ℝ≥0∞) = c := by
    simpa using congrArg (fun ρ : Measure E ↦ ρ Set.univ) hν
  apply ProbabilityMeasure.toMeasure_injective
  simpa [← hc] using hν

variable [DiscreteMeasurableSpace E]
variable (p : Kernel E E) [IsMarkovKernel p] [Kernel.IsIrreducible (Measure.count : Measure E) p]

/-- An invariant probability measure for a count-irreducible discrete Markov kernel gives
positive mass to every state, so every state of its coordinate process is recurrent. -/
private theorem pathLaw_recurrent_of_invariant [Countable E]
    {π : ProbabilityMeasure E} (hπ : Kernel.Invariant p (π : Measure E)) :
    IsRecurrentMarkovChain p.pathLaw Function.eval := by
  intro x
  exact positiveRecurrentState_isRecurrentState (κ := fun n : ℕ ↦ p ^ n) x
    (posRecurrent_of_invariantMass_pos (κ := fun n : ℕ ↦ p ^ n)
      (P := p.pathLaw) (X := Function.eval) (by simpa only [pow_one] using hπ)
      (hπ.apply_singleton_pos x))

/-- A discrete Markov kernel irreducible with respect to counting measure has at most one
invariant probability distribution. An invariant probability yields a recurrent realization,
so the return-cycle comparison gives proportionality and total mass one fixes the scalar. -/
theorem invariantDistributions_subsingleton_of_irreducible :
    Set.Subsingleton (invariantDistributions p) := by
  have : Countable E := Kernel.countable_of_count_irreducible p
  intro μ hμ ν hν
  have hμinv := (mem_invariantDistributions_iff p μ).1 hμ
  have hνinv := (mem_invariantDistributions_iff p ν).1 hν
  obtain ⟨c, _, hscale⟩ :=
    invariantMeasures_unique_up_to_scale_of_count_irreducible
      (κ := p) (P := p.pathLaw) (X := Function.eval)
      (pathLaw_recurrent_of_invariant p hμinv) hμinv hνinv
      (fun x ↦ measure_lt_top (μ : Measure E) {x})
      (fun x ↦ measure_lt_top (ν : Measure E) {x})
      (IsProbabilityMeasure.ne_zero (μ := (μ : Measure E)))
      (IsProbabilityMeasure.ne_zero (μ := (ν : Measure E)))
  exact (probabilityMeasure_eq_of_measure_eq_smul hscale).symm

/-- Two probability measures invariant under the same discrete Markov kernel irreducible
with respect to counting measure are equal. -/
theorem eq_of_isInvariantDistribution_of_irreducible
    {μ ν : ProbabilityMeasure E}
    (hμ : Kernel.Invariant p (μ : Measure E)) (hν : Kernel.Invariant p (ν : Measure E)) :
    μ = ν :=
  invariantDistributions_subsingleton_of_irreducible p
    ((mem_invariantDistributions_iff p μ).2 hμ) ((mem_invariantDistributions_iff p ν).2 hν)

end ProbabilityTheory

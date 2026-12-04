/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

public import ReasLib.Probability.Kernel.Reachability
import ReasLib.Probability.Kernel.MeasureComp

/-!
# Invariant distributions of Markov kernels

A probability law is invariant when evolving it through the kernel leaves its
underlying measure fixed. Invariance is preserved by scaling the measure and
by taking powers of the kernel. On a countable state space, invariance gives a
weighted sum formula for each singleton mass. Positive mass propagates along
positive transitions, so an invariant probability measure for a
counting-measure-irreducible Markov kernel charges every measurable singleton.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 17–18.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace ProbabilityTheory

universe u

variable {E : Type u} [MeasurableSpace E]

/-- The set of probability measures whose underlying measures are invariant under the kernel
`p`. -/
@[expose] def invariantDistributions (p : Kernel E E) : Set (ProbabilityMeasure E) :=
  {μ | Kernel.Invariant p (μ : Measure E)}

/-- A probability measure belongs to `invariantDistributions p` exactly when its underlying
measure is invariant under `p`. -/
theorem mem_invariantDistributions_iff (p : Kernel E E) (μ : ProbabilityMeasure E) :
    μ ∈ invariantDistributions p ↔ Kernel.Invariant p (μ : Measure E) := by
  rfl

/-- Scaling a measure invariant under an endokernel preserves invariance for any scalar
in `ℝ≥0∞`. -/
theorem Kernel.Invariant.smul {κ : Kernel E E} {μ : Measure E}
    (hμ : Kernel.Invariant κ μ) (a : ℝ≥0∞) : Kernel.Invariant κ (a • μ) := by
  rw [Kernel.Invariant, Measure.bind_smul, hμ.def]
  exact κ.aemeasurable

/-- A measure invariant under an endokernel is invariant under every natural power. -/
theorem Kernel.Invariant.pow {κ : Kernel E E} {μ : Measure E}
    (hμ : Kernel.Invariant κ μ) (n : ℕ) : Kernel.Invariant (κ ^ n) μ := by
  induction n with
  | zero =>
      rw [pow_zero]
      exact Measure.id_comp
  | succ n ih =>
      rw [Kernel.pow_add, pow_one]
      exact ih.comp hμ

/-- An invariant probability measure for a count-irreducible Markov kernel assigns strictly
positive mass to every singleton, provided singletons are measurable. -/
theorem Kernel.Invariant.apply_singleton_pos [MeasurableSingletonClass E]
    {κ : Kernel E E} [IsMarkovKernel κ] [Kernel.IsIrreducible (Measure.count : Measure E) κ]
    {π : ProbabilityMeasure E} (hπ : Kernel.Invariant κ (π : Measure E)) (x : E) :
    0 < (π : Measure E) {x} := by
  have : Countable E := Kernel.countable_of_count_irreducible κ
  have hsource : ∃ y : E, 0 < (π : Measure E) {y} := by
    by_contra! hnone
    have hzero : (π : Measure E) = 0 :=
      Measure.ext_of_singleton fun y ↦ le_antisymm (hnone y) bot_le
    exact MeasureTheory.IsProbabilityMeasure.ne_zero (μ := (π : Measure E)) hzero
  obtain ⟨y, hy⟩ := hsource
  obtain ⟨n, hn⟩ := exists_mem_positiveTransitionStepSet κ y x
  rw [← (hπ.pow n).def, Measure.bind_kernel_apply _ _ (measurableSet_singleton x)]
  calc
    0 < ∫⁻ z in ({y} : Set E), (κ ^ n) z {x} ∂(π : Measure E) := by
      rw [lintegral_singleton]
      exact ENNReal.mul_pos ((mem_positiveTransitionStepSet_iff κ y x n).1 hn).ne' hy.ne'
    _ ≤ ∫⁻ z, (κ ^ n) z {x} ∂(π : Measure E) := by
      simpa only [Measure.restrict_univ] using
        lintegral_mono_set (μ := (π : Measure E)) (f := fun z ↦ (κ ^ n) z {x})
          (Set.subset_univ ({y} : Set E))

end ProbabilityTheory

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Kernel.Invariance
import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

public import ReasLib.Probability.Kernel.Reachability
import ReasLib.Probability.Kernel.MeasureComp
public import ReasLib.Probability.Kernel.MarkovSemigroup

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

/-- On a countable space with measurable singletons, an invariant measure's mass at
`{y}` is the sum of its singleton masses weighted by the `n`-step masses into `{y}`. -/
theorem Kernel.Invariant.apply_singleton_eq_tsum_pow [Countable E] [MeasurableSingletonClass E]
    {κ : Kernel E E} {μ : Measure E}
    (hμ : Kernel.Invariant κ μ) (n : ℕ) (y : E) :
    μ {y} = ∑' z : E, μ {z} * (κ ^ n) z {y} := by
  conv_lhs => rw [← (hμ.pow n).def]
  rw [Measure.comp_eq_sum_of_countable, Measure.sum_apply _ (measurableSet_singleton y)]
  exact tsum_congr fun z ↦ by rw [Measure.smul_apply]; rfl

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

/-- A measure invariant under the one-step kernel of a discrete-time Markov semigroup is
invariant under every time kernel of the semigroup. -/
theorem IsMarkovSemigroup.invariant_nat
    {κ : ℕ → Kernel E E} (hκ : IsMarkovSemigroup κ)
    {ν : Measure E} (hν : Kernel.Invariant (κ 1) ν) (n : ℕ) :
    Kernel.Invariant (κ n) ν := by
  induction n with
  | zero =>
      rw [hκ.zero_eq]
      exact Measure.id_comp
  | succ n ih =>
      rw [← hκ.comp_eq n 1]
      exact hν.comp ih

/-- If a one-step invariant measure charges a singleton `{x}`, and a positive-time kernel
assigns positive mass from `x` to `{y}`, then the measure also charges `{y}`. -/
theorem singletonMass_pos_of_invariant_of_posStepMass [MeasurableSingletonClass E]
    {κ : ℕ → Kernel E E} {x y : E} (hκ : IsMarkovSemigroup κ)
    {ν : Measure E} (hν : Kernel.Invariant (κ 1) ν) (hxmass : 0 < ν ({x} : Set E))
    (hstep : ∃ n : ℕ, 0 < n ∧ 0 < (κ n) x ({y} : Set E)) :
    0 < ν ({y} : Set E) := by
  obtain ⟨n, -, hxy⟩ := hstep
  rw [← (IsMarkovSemigroup.invariant_nat hκ hν n).def,
    Measure.bind_kernel_apply _ _ (measurableSet_singleton y)]
  calc
    0 < ∫⁻ z in ({x} : Set E), (κ n) z {y} ∂ν := by
      rw [lintegral_singleton]
      exact ENNReal.mul_pos hxy.ne' hxmass.ne'
    _ ≤ ∫⁻ z, (κ n) z {y} ∂ν := by
      simpa only [Measure.restrict_univ] using
        lintegral_mono_set (μ := ν) (f := fun z ↦ (κ n) z {y})
          (Set.subset_univ ({x} : Set E))

end ProbabilityTheory

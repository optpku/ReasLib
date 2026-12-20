/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ReasLib.Probability.Kernel.Period.Irreducible
public import Mathlib.Probability.Kernel.Composition.ParallelComp
import Mathlib.Probability.Kernel.Composition.Lemmas
import ReasLib.Probability.Kernel.MeasureComp

/-!
# Parallel composition of Markov kernels

Parallel composition evolves the two coordinates independently. Taking a power
of the parallel composition gives the parallel composition of the same powers of
the factors, and the product of invariant probability measures is invariant for
the resulting kernel. For aperiodic discrete factors irreducible with respect to
counting measure, the parallel composition is also irreducible with respect to
counting measure.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 18.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory.Kernel

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
variable {κ : Kernel E E} {η : Kernel F F}
variable [hκ : IsMarkovKernel κ] [hη : IsMarkovKernel η]

/-- The parallel composition of two Markov kernels evolves for `n` steps by applying each
factor's `n`-step kernel independently. -/
theorem parallelComp_pow (n : ℕ) : (κ ∥ₖ η) ^ n = (κ ^ n) ∥ₖ (η ^ n) := by
  induction n with
  | zero => exact id_parallelComp_id.symm
  | succ n ih =>
      rw [pow_succ, ih, pow_succ κ, pow_succ η]
      exact parallelComp_comp_parallelComp

/-- The product of invariant probability measures for two Markov kernels is invariant under
their parallel composition. -/
theorem Invariant.parallelComp {μ : ProbabilityMeasure E} {ν : ProbabilityMeasure F}
    (hμ : Invariant κ (μ : Measure E)) (hν : Invariant η (ν : Measure F)) :
    Invariant (κ ∥ₖ η) ((μ : Measure E).prod (ν : Measure F)) := by
  change (κ ∥ₖ η) ∘ₘ ((μ : Measure E).prod (ν : Measure F)) = _
  rw [← show (Kernel.id ∥ₖ η) ∘ₖ (κ ∥ₖ Kernel.id) = κ ∥ₖ η by
    rw [parallelComp_comp_parallelComp, id_comp, comp_id],
    ← Measure.comp_assoc, ← Measure.prod_comp_left, hμ.def,
    ← Measure.prod_comp_right, hν.def]

/-- Two discrete Markov kernels that are aperiodic and irreducible with respect to counting
measure have a parallel composition that is irreducible with respect to counting measure. -/
theorem IsIrreducible.parallelComp_of_aperiodic
    [DiscreteMeasurableSpace E] [DiscreteMeasurableSpace F]
    [IsIrreducible (Measure.count : Measure E) κ]
    [IsIrreducible (Measure.count : Measure F) η]
    (hκaper : IsAperiodic κ) (hηaper : IsAperiodic η) :
    IsIrreducible (Measure.count : Measure (E × F)) (κ ∥ₖ η) := by
  constructor
  intro A _ hA a
  obtain ⟨b, hb⟩ := nonempty_of_measure_ne_zero hA.ne'
  obtain ⟨r₁, hr₁, N₁, h₁⟩ := exists_eventual_period_residue (κ := κ) a.1 b.1
  obtain ⟨r₂, hr₂, N₂, h₂⟩ := exists_eventual_period_residue (κ := η) a.2 b.2
  rw [hκaper a.1] at hr₁
  rw [hηaper a.2] at hr₂
  have hr₁zero := Nat.lt_one_iff.mp hr₁
  have hr₂zero := Nat.lt_one_iff.mp hr₂
  let N := max N₁ N₂
  refine ⟨N, lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr hb))⟩
  have hmass₁ : 0 < (κ ^ N) a.1 {b.1} :=
    (mem_positiveTransitionStepSet_iff κ a.1 b.1 N).1 (by
      simpa [hκaper a.1, hr₁zero] using h₁ N (le_max_left N₁ N₂))
  have hmass₂ : 0 < (η ^ N) a.2 {b.2} :=
    (mem_positiveTransitionStepSet_iff η a.2 b.2 N).1 (by
      simpa [hηaper a.2, hr₂zero] using h₂ N (le_max_right N₁ N₂))
  rcases b with ⟨x, y⟩
  rw [parallelComp_pow, ← Set.singleton_prod_singleton, parallelComp_apply_prod]
  exact ENNReal.mul_pos hmass₁.ne' hmass₂.ne'

end ProbabilityTheory.Kernel

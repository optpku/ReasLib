/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.PMF.Uniform
public import ReasLib.Probability.Kernel.TranslationMatrix
public import ReasLib.Probability.Process.Markov.ReturnCycle
public import ReasLib.Probability.Process.Markov.InvariantUniqueness
import Mathlib.Probability.Distributions.Uniform

/-!
# Positive recurrence of translation-invariant random walks

An irreducible walk on a countable, discretely measurable additive commutative group
is positive recurrent exactly when the group is finite. Translation invariance
forces an invariant probability to give equal positive mass to every singleton,
and on a finite group the uniform probability is invariant. The criterion is
stated for both translation kernels and transition matrices depending only on
the displacement.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

universe u v

variable {G : Type u} [AddCommGroup G]
variable {Ω : Type v} [MeasurableSpace Ω]
variable [Countable G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- An invariant probability measure of a count-irreducible translation kernel gives
the same mass to a singleton and each of its translates. -/
private theorem invariantDistribution_apply_singleton_add_eq
    (ν : ProbabilityMeasure G)
    [Kernel.IsIrreducible (Measure.count : Measure G) (Kernel.translate (ν : Measure G))]
    {π : ProbabilityMeasure G}
    (hπ : Kernel.Invariant (Kernel.translate (ν : Measure G)) (π : Measure G))
    (x a : G) :
    (π : Measure G) {x + a} = (π : Measure G) {x} := by
  have hf : Measurable (fun g : G ↦ a + g) := Measurable.of_discrete
  let πa := π.map (fun g : G ↦ a + g)
  have hπa : Kernel.Invariant (Kernel.translate (ν : Measure G)) (πa : Measure G) := by
    rw [show (πa : Measure G) = (π : Measure G).map (fun g ↦ a + g) from
      ProbabilityMeasure.toMeasure_map π]
    exact hπ.map_add_translate a
  have hEq : πa = π :=
    eq_of_isInvariantDistribution_of_irreducible (Kernel.translate (ν : Measure G)) hπa hπ
  have hpreimage : (fun g : G ↦ a + g) ⁻¹' ({x + a} : Set G) = {x} := by
    ext g
    simp [add_comm x a]
  calc
    (π : Measure G) {x + a} = (πa : Measure G) {x + a} := by rw [hEq]
    _ = (π : Measure G) {x} := by
      rw [ProbabilityMeasure.map_apply' π hf.aemeasurable (measurableSet_singleton (x + a)),
        hpreimage]

/-- The uniform probability measure on a finite additive commutative group is invariant
under the translation kernel of any probability step law. -/
private theorem uniformProbabilityMeasure_isInvariant_translate
    (ν : ProbabilityMeasure G) [instFintype : Fintype G] :
    let π : ProbabilityMeasure G := ⟨(PMF.uniformOnFintype G).toMeasure, inferInstance⟩
    Kernel.Invariant (Kernel.translate (ν : Measure G)) (π : Measure G) := by
  classical
  let π : ProbabilityMeasure G := ⟨(PMF.uniformOnFintype G).toMeasure, inferInstance⟩
  change Kernel.Invariant (Kernel.translate (ν : Measure G)) (π : Measure G)
  rw [← discreteMatrixKernel_singletonMass (Kernel.translate (ν : Measure G)),
    discreteMatrixKernel_invariant_iff]
  intro y
  have hmass (x : G) : (π : Measure G) {x} = (Fintype.card G : ℝ≥0∞)⁻¹ := by
    change (PMF.uniformOnFintype G).toMeasure {x} = _
    rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
      PMF.uniformOnFintype_apply]
  have hsum : (∑' x : G, (ν : Measure G) {x}) = 1 := by
    simpa only [Set.indicator_univ, measure_univ] using
      (ν : Measure G).tsum_indicator_apply_singleton Set.univ MeasurableSet.univ
  simp_rw [hmass, Kernel.translate_apply_singleton, ENNReal.tsum_mul_left]
  rw [show (∑' x : G, (ν : Measure G) {y - x}) = ∑' x : G, (ν : Measure G) {x} from
    (Equiv.subLeft y).tsum_eq (fun x : G ↦ (ν : Measure G) {x}), hsum, mul_one]

/-- A count-irreducible translation kernel of a probability step law on a countable,
discretely measurable additive commutative group admits an invariant probability exactly
when the group is finite. Its invariant law has constant singleton masses, and on a
finite group the uniform law is invariant. -/
theorem Kernel.invariantDistributions_translate_ne_empty_iff_finite
    (ν : ProbabilityMeasure G)
    [Kernel.IsIrreducible (Measure.count : Measure G) (Kernel.translate (ν : Measure G))] :
    invariantDistributions (Kernel.translate (ν : Measure G)) ≠ ∅ ↔ Finite G := by
  constructor
  · intro h
    obtain ⟨π, hπmem⟩ := Set.nonempty_iff_ne_empty.2 h
    have hπ := (mem_invariantDistributions_iff _ π).1 hπmem
    have hconst (x : G) : (π : Measure G) {x} = (π : Measure G) {0} := by
      simpa only [zero_add] using invariantDistribution_apply_singleton_add_eq ν hπ 0 x
    by_contra hfinite
    have hsum : (∑' x : G, (π : Measure G) {x}) = 1 := by
      simpa using (π : Measure G).tsum_indicator_apply_singleton Set.univ MeasurableSet.univ
    have hinfinite := @ENNReal.tsum_const_eq_top_of_ne_zero G
      (not_finite_iff_infinite.mp hfinite) _ (hπ.apply_singleton_pos 0).ne'
    simp_rw [hconst] at hsum
    exact ENNReal.one_ne_top (hsum.symm.trans hinfinite)
  · intro hfinite
    let f := @Fintype.ofFinite G hfinite
    let π : ProbabilityMeasure G := ⟨(@PMF.uniformOnFintype G f inferInstance).toMeasure,
      inferInstance⟩
    exact Set.nonempty_iff_ne_empty.1 ⟨π, (mem_invariantDistributions_iff _ π).2
      (uniformProbabilityMeasure_isInvariant_translate ν (instFintype := f))⟩

/-- An irreducible random walk on a countable, discretely measurable additive commutative
group with probability step law `ν` is positive recurrent exactly when the group is finite.
Positive recurrence gives an invariant probability, and such a probability charges every
state and gives finite expected first positive return times. -/
theorem isPositiveRecurrent_iff_finite_of_translate
    (ν : ProbabilityMeasure G)
    (P : G → ProbabilityMeasure Ω) (X : ℕ → Ω → G)
    [hReal : IsMarkovProcessRealization (fun n : ℕ ↦ Kernel.translate (ν : Measure G) ^ n) P X]
    [hIrr : Kernel.IsIrreducible (Measure.count : Measure G) (Kernel.translate (ν : Measure G))] :
    IsPositiveRecurrentMarkovChain P X ↔ Finite G := by
  rw [← Kernel.invariantDistributions_translate_ne_empty_iff_finite ν]
  constructor
  · intro h
    obtain ⟨π, hπ, _⟩ := existsInvariantDistribution_of_posRecurrent
      (κ := fun n : ℕ ↦ Kernel.translate (ν : Measure G) ^ n) 0 (h 0)
    exact Set.nonempty_iff_ne_empty.1 ⟨π, (mem_invariantDistributions_iff _ π).2
      (by simpa only [pow_one] using hπ)⟩
  · intro h x
    obtain ⟨π, hπmem⟩ := Set.nonempty_iff_ne_empty.2 h
    have hπ := (mem_invariantDistributions_iff _ π).1 hπmem
    exact posRecurrent_of_invariantMass_pos
      (κ := fun n : ℕ ↦ Kernel.translate (ν : Measure G) ^ n)
      (by simpa only [pow_one] using hπ) (hπ.apply_singleton_pos x)

/-- An irreducible random walk on a countable, discretely measurable additive commutative
group whose transition entries depend only on the displacement is positive recurrent
exactly when the group is finite. The Markov realization makes the origin row a probability
measure, which is the walk's increment law. -/
theorem isPositiveRecurrent_iff_finite_of_translationInvariant
    (p : G → G → ℝ≥0∞)
    (htranslation : IsTranslationInvariantStepMatrix p)
    (P : G → ProbabilityMeasure Ω) (X : ℕ → Ω → G)
    [hReal : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    [hIrr : Kernel.IsIrreducible (Measure.count : Measure G) (discreteMatrixKernel p)] :
    IsPositiveRecurrentMarkovChain P X ↔ Finite G := by
  have hMarkov : IsMarkovKernel (discreteMatrixKernel p) := by
    simpa only [pow_one] using hReal.semigroup.isMarkovKernel 1
  let ν : ProbabilityMeasure G := ⟨discreteMatrixKernel p 0, hMarkov.isProbabilityMeasure 0⟩
  have hkernel := Kernel.discreteMatrixKernel_eq_translate p ν rfl htranslation
  exact isPositiveRecurrent_iff_finite_of_translate ν P X
    (hReal := by simpa only [hkernel] using hReal) (hIrr := by simpa only [hkernel] using hIrr)

end ProbabilityTheory

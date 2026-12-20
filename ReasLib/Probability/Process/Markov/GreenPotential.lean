/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Markov.Recurrence
public import ReasLib.Probability.Kernel.Harmonic

import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Harmonicity of Green potentials

The expected number of visits to a target at positive times is the
one-step integral of the full Green column at that target. When this
column is finite everywhere, the identity also holds for the real
integral. For a transient target, the resulting real Green potential
is harmonic away from the target.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 19.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

variable {E Ω : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace Ω]

/-- The singleton mass of a realized transition kernel is the corresponding state probability
under the starting law. -/
private theorem transitionSingleton_eq_stateProbability
    {κ : ℕ → Kernel E E} (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [hReal : IsMarkovProcessRealization κ P X] (n : ℕ) (x a : E) :
    κ n x {a} = (P x : Measure Ω) {ω | X n ω = a} := by
  change κ n x ({a} : Set E) = (P x : Measure Ω) (X n ⁻¹' {a})
  rw [← hReal.transition_eq x n, Measure.map_apply (hReal.measurable_process n)
    (measurableSet_singleton a)]

/-- The positive-time Green function sums the successor-time state probabilities. -/
private theorem greenFunctionFrom_one_eq_tsum_succStateProbabilities
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    (hX : IsStochasticProcess X) (x a : E) :
    greenFunctionFrom P X 1 x a = ∑' n : ℕ, (P x : Measure Ω) {ω | X (n + 1) ω = a} := by
  rw [greenFunctionFrom_one_eq_tsum_positiveStateProbabilities P X hX x a,
    tsum_eq_zero_add' ENNReal.summable]
  simp

/-- The positive-time Green function is the one-step lower integral of the full Green column
against the transition row at the starting state. -/
theorem greenFunctionFrom_one_eq_lintegral
    {κ : ℕ → Kernel E E} (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [hReal : IsMarkovProcessRealization κ P X] (x a : E) :
    greenFunctionFrom P X 1 x a = ∫⁻ y, greenFunction P X y a ∂κ 1 x := by
  simp_rw [greenFunction_eq_tsum_stateProbabilities P X hReal.measurable_process,
    ← transitionSingleton_eq_stateProbability (κ := κ) P X]
  rw [lintegral_tsum (fun n ↦ ((κ n).measurable_coe (measurableSet_singleton a)).aemeasurable),
    greenFunctionFrom_one_eq_tsum_succStateProbabilities P X hReal.measurable_process]
  refine tsum_congr fun n ↦ ?_
  rw [← transitionSingleton_eq_stateProbability (κ := κ) P X, Nat.add_comm n 1,
    ← hReal.semigroup.comp_eq 1 n, Kernel.comp_apply' _ _ _ (measurableSet_singleton a)]

/-- If the full Green column at `a` is finite everywhere, its real-valued version is integrable
against each one-step row and its row integral equals the real positive-time Green function. -/
theorem integral_greenFunction_toReal_eq_greenFunctionFrom_one
    {κ : ℕ → Kernel E E} (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [hReal : IsMarkovProcessRealization κ P X] {a : E}
    (hfinite : ∀ y, greenFunction P X y a < ⊤) (x : E) :
    Integrable (fun y ↦ (greenFunction P X y a).toReal) (κ 1 x) ∧
      (∫ y, (greenFunction P X y a).toReal ∂κ 1 x) =
        (greenFunctionFrom P X 1 x a).toReal := by
  have hmeas : Measurable (fun y ↦ greenFunction P X y a) := by
    simp_rw [greenFunction_eq_tsum_stateProbabilities P X hReal.measurable_process,
      ← transitionSingleton_eq_stateProbability (κ := κ) P X]
    exact Measurable.tsum fun n ↦ (κ n).measurable_coe (measurableSet_singleton a)
  have hstep := greenFunctionFrom_one_eq_lintegral (κ := κ) P X x a
  have hbound := hfinite x
  rw [greenFunction_eq_dirac_add_greenFunctionFrom_one (κ := κ) P X x a, hstep] at hbound
  refine ⟨integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable
    (ENNReal.add_lt_top.mp hbound).2.ne, ?_⟩
  rw [integral_toReal hmeas.aemeasurable (Filter.Eventually.of_forall hfinite), hstep]

/-- For a transient target `a`, the real Green potential is harmonic outside `{a}` for the
one-step kernel of the realized Markov semigroup. -/
theorem greenFunction_isHarmonicOutside_of_isTransientState
    {κ : ℕ → Kernel E E} (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [IsMarkovProcessRealization κ P X] {a : E} (ha : IsTransientState P X a) :
    IsHarmonicOutside (κ 1) ({a} : Set E) (fun x ↦ (greenFunction P X x a).toReal) := by
  intro x hx
  have hstep := integral_greenFunction_toReal_eq_greenFunctionFrom_one (κ := κ) P X
    (greenFunction_lt_top_of_isTransientState (κ := κ) P X ha) x
  refine ⟨hstep.1, ?_⟩
  rw [hstep.2]
  change (greenFunction P X x a).toReal = (greenFunctionFrom P X 1 x a).toReal
  rw [greenFunction_eq_dirac_add_greenFunctionFrom_one (κ := κ) P X x a,
    Measure.dirac_apply, Set.indicator_of_notMem hx, zero_add]

end ProbabilityTheory

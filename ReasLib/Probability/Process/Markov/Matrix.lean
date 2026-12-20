/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.Matrix
public import ReasLib.Probability.TransitionMatrix
public import ReasLib.Probability.Process.Markov.Realization
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import ReasLib.Probability.Process.Markov.OneStep
import ReasLib.Probability.Process.Markov.FiniteDimensional

/-!
# Realizations of transition matrices

The one-step conditional laws for a stochastic matrix make the canonical
coordinate process a realization of the corresponding kernel powers.
Two such realizations started at the same state agree on the joint law
at strictly increasing finite sequences of times beginning at zero.
Expectations at a fixed time are integrals against the corresponding
kernel power, and existence of a realization implies row stochasticity.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 17 and 18.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory

noncomputable section

universe u v w

namespace ProbabilityTheory

variable {E : Type u} [MeasurableSpace E] [DiscreteMeasurableSpace E]

/-- If the path law `P x` starts at `x` and its one-step conditional event probabilities given
the coordinate history are prescribed by the stochastic matrix `p`, the canonical coordinate
process realizes the powers of the matrix kernel. -/
theorem canonicalProcess_realizes_matrixPowers
    (p : E → E → ENNReal) (hp : IsStochasticMatrix p)
    (P : E → ProbabilityMeasure (ℕ → E))
    (hstart : ∀ x : E, (P x : Measure (ℕ → E)).map (Function.eval 0) = Measure.dirac x)
    (hstep :
      ∀ x : E, ∀ ⦃A : Set E⦄, MeasurableSet A → ∀ n : ℕ,
        (P x)⟦Function.eval (n + 1) ⁻¹' A | generatedFiltrationSpace Function.eval n⟧ =ᵐ[
            (P x : Measure (ℕ → E))]
          fun ω ↦ ((discreteMatrixKernel p) (Function.eval n ω)).real A) :
    IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P Function.eval := by
  -- Unit row sums make the matrix kernel Markov, so the one-step criterion applies.
  exact @isMarkovProcessRealization_of_oneStepKernel E _ (ℕ → E) _
    (discreteMatrixKernel p) (discreteMatrixKernel_isMarkovKernel p hp) P Function.eval
    (fun n ↦ measurable_pi_apply n) hstart hstep

variable {Ω : Type v} [MeasurableSpace Ω]
variable {Ω' : Type w} [MeasurableSpace Ω']

/-- Two realizations of the powers of the same matrix kernel have equal finite-dimensional
distributions from the same starting state at strictly increasing finite sequences of times
beginning at zero. -/
theorem finiteDimensionalDistribution_eq_of_same_matrixKernel
    (p : E → E → ENNReal)
    {P : E → ProbabilityMeasure Ω} {Q : E → ProbabilityMeasure Ω'}
    {X : ℕ → Ω → E} {Y : ℕ → Ω' → E}
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) Q Y]
    (x : E) {n : ℕ} (times : Fin (n + 1) → ℕ)
    (h_zero : times 0 = 0) (htimes : StrictMono times) :
    (P x : Measure Ω).map (fun ω i ↦ X (times i) ω) =
      (Q x : Measure Ω').map (fun ω i ↦ Y (times i) ω) := by
  have hReal : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X :=
    inferInstance
  -- The semigroup at time one supplies the Markov-kernel law for the matrix kernel.
  have hMarkovKernel : IsMarkovKernel (discreteMatrixKernel p) := by
    simpa only [pow_one] using hReal.semigroup.isMarkovKernel 1
  exact @finiteDimensionalDistribution_eq_of_same_oneStepKernel E _ Ω _ Ω' _
    (discreteMatrixKernel p) hMarkovKernel P Q X Y inferInstance inferInstance
    x n times h_zero htimes

open scoped ENNReal in
/-- For a realization of the matrix-kernel powers, the expectation of an observable of the
time-`n` state equals its integral against the `n`-step kernel row at the starting state. -/
lemma markovRealization_integral_comp_transition_eq
    {p : E → E → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [hReal : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
    {g : E → ℝ} (x : E) (n : ℕ) :
    (P x : Measure Ω)[fun ω ↦ g (X n ω)] =
      ∫ z, g z ∂((discreteMatrixKernel p ^ n) x) := by
  have hXn : Measurable (X n) := hReal.measurable_process n
  -- Move the observable to the one-time marginal of the realization, then rewrite that marginal
  -- with the prescribed `n`-step transition law.
  rw [← hReal.transition_eq x n]
  exact (integral_map hXn.aemeasurable
    (Measurable.of_discrete : Measurable g).aestronglyMeasurable).symm

open scoped ENNReal in
/-- A realization of the powers of `discreteMatrixKernel p` makes `p`
row-stochastic. -/
lemma stochasticMatrix_of_markovProcessRealization
    {p : E → E → ℝ≥0∞} (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X] :
    IsStochasticMatrix p := by
  have hReal : IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X :=
    inferInstance
  have hMarkov : IsMarkovKernel (discreteMatrixKernel p) := by
    simpa only [pow_one] using hReal.semigroup.isMarkovKernel 1
  intro x
  simpa only [discreteMatrixKernel_univ] using
    (@IsMarkovKernel.isProbabilityMeasure _ _ _ _ _ hMarkov x).measure_univ

end ProbabilityTheory

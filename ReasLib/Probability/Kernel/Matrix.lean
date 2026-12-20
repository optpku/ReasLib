/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.MeasureComp
public import ReasLib.Probability.Kernel.SubMarkov
public import Mathlib.Probability.Kernel.Invariance
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Kernels from discrete matrices

`discreteMatrixKernel` turns a matrix of extended nonnegative weights into a
kernel on a discrete measurable input space by making each row a weighted sum of
Dirac measures. Its values on measurable sets are sums of the corresponding entries.
For countable output with measurable singletons, a kernel is recovered from its
singleton masses.

Row sums characterize the total masses and give conditions for rowwise finiteness,
the Markov property and the sub-Markov property. For square matrices, the module
also defines the law after `n` steps and expresses invariance on countable discrete
spaces by a balance equation at each singleton.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 8, 17 and 18.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

universe u v

variable {Ω₁ : Type u} {Ω₂ : Type v}
variable [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
variable [DiscreteMeasurableSpace Ω₁]

/-- A nonnegative matrix on a discrete measurable input space defines a kernel whose fiber
at `i` is the sum of Dirac masses weighted by the entries of row `i`. -/
@[expose] noncomputable def discreteMatrixKernel (K : Ω₁ → Ω₂ → ℝ≥0∞) : Kernel Ω₁ Ω₂ :=
  ⟨fun i ↦ Measure.sum fun j : Ω₂ ↦ K i j • Measure.dirac j, Measurable.of_discrete⟩

-- Proof sketch: `discreteMatrixKernel` is defined rowwise by the sum of weighted Dirac
-- masses coming from the matrix entries.
/-- The matrix kernel evaluates to the discrete measure represented by the corresponding row. -/
@[simp]
theorem discreteMatrixKernel_apply (K : Ω₁ → Ω₂ → ℝ≥0∞) (i : Ω₁) :
    discreteMatrixKernel K i = Measure.sum (fun j : Ω₂ ↦ K i j • Measure.dirac j) := rfl

open scoped Classical in
/-- The mass of a measurable set `B` under the `i`th row of a matrix kernel is
the sum of that row's entries indexed by `B`. -/
theorem discreteMatrixKernel_apply_set (K : Ω₁ → Ω₂ → ℝ≥0∞) (i : Ω₁)
    (B : Set Ω₂) (hB : MeasurableSet B) :
    discreteMatrixKernel K i B = ∑' j : Ω₂, if j ∈ B then K i j else 0 := by
  rw [discreteMatrixKernel_apply, Measure.sum_apply _ hB]
  refine tsum_congr fun j ↦ ?_
  rw [Measure.smul_apply, Measure.dirac_apply' j hB]
  by_cases hj : j ∈ B
  · simp [hj, smul_eq_mul]
  · simp [hj, smul_eq_mul]

/-- The mass of a measurable singleton under the `i`th row of the matrix kernel is
the corresponding matrix entry. -/
theorem discreteMatrixKernel_singleton [MeasurableSingletonClass Ω₂]
    (K : Ω₁ → Ω₂ → ℝ≥0∞) (i : Ω₁) (j : Ω₂) :
    discreteMatrixKernel K i ({j} : Set Ω₂) = K i j := by
  rw [discreteMatrixKernel_apply]
  exact Measure.sum_smul_dirac_singleton

/-- A kernel with discrete input and countable output with measurable singletons is
reconstructed from the singleton masses of its rows. -/
theorem discreteMatrixKernel_singletonMass [Countable Ω₂] [MeasurableSingletonClass Ω₂]
    (κ : Kernel Ω₁ Ω₂) :
    discreteMatrixKernel (fun x y ↦ κ x {y}) = κ :=
  Kernel.ext fun x ↦ Measure.ext_of_singleton fun y ↦ discreteMatrixKernel_singleton _ x y

section Singleton

variable {E : Type u} [MeasurableSpace E] [DiscreteMeasurableSpace E]

/-- Evaluating a square matrix kernel on a singleton recovers the corresponding matrix entry. -/
@[simp] theorem discreteMatrixKernel_apply_singleton
    (p : E → E → ℝ≥0∞) (x y : E) :
    discreteMatrixKernel p y ({x} : Set E) = p y x :=
  discreteMatrixKernel_singleton p y x

end Singleton

section Iteration

variable {E : Type u} [MeasurableSpace E] [DiscreteMeasurableSpace E]

/-- The `n`-step law obtained by evolving the initial distribution `μ` under the transition
matrix `p`. -/
@[expose] noncomputable def nStepLaw (p : E → E → ℝ≥0∞)
    [IsMarkovKernel (discreteMatrixKernel p)] (μ : ProbabilityMeasure E) (n : ℕ) :
    ProbabilityMeasure E :=
  let κn := discreteMatrixKernel p ^ n
  ⟨κn ∘ₘ (μ : Measure E), (κn.compProbabilityMeasure μ).property⟩

/-- The underlying measure of the `n`-step law is the composition of the `n`th kernel power
with the initial law. -/
@[simp] theorem nStepLaw_toMeasure (p : E → E → ℝ≥0∞)
    [IsMarkovKernel (discreteMatrixKernel p)] (μ : ProbabilityMeasure E) (n : ℕ) :
    (nStepLaw p μ n : Measure E) = (discreteMatrixKernel p ^ n) ∘ₘ (μ : Measure E) := rfl

end Iteration

/-- A measure on a countable discrete measurable space is invariant under a matrix kernel
exactly when the measure's singleton masses satisfy the column-balance equations. -/
theorem discreteMatrixKernel_invariant_iff [Countable Ω₁]
    (K : Ω₁ → Ω₁ → ℝ≥0∞) (μ : Measure Ω₁) :
    Kernel.Invariant (discreteMatrixKernel K) μ ↔
      ∀ j, (∑' i, μ {i} * K i j) = μ {j} := by
  rw [Kernel.Invariant, Measure.ext_iff_singleton]
  have h (j : Ω₁) :
      μ.bind (discreteMatrixKernel K) {j} = ∑' i, μ {i} * K i j := by
    rw [Measure.bind_apply (measurableSet_singleton j) (Kernel.aemeasurable _),
      lintegral_countable']
    simp_rw [discreteMatrixKernel_singleton, mul_comm (K _ j)]
  simp_rw [h]

/-- The total mass of the `i`th row of the matrix kernel is the row sum `∑' j, K i j`. -/
theorem discreteMatrixKernel_univ (K : Ω₁ → Ω₂ → ℝ≥0∞) (i : Ω₁) :
    discreteMatrixKernel K i Set.univ = ∑' j, K i j := by
  rw [discreteMatrixKernel_apply, Measure.sum_apply _ MeasurableSet.univ]
  simp

-- Proof sketch: evaluate the row measure on `Set.univ` and identify it with the row sum
-- `∑' j, K i j` coming from the explicit sum of weighted Dirac measures.
/-- Finite row sums give a rowwise finite transition kernel. -/
theorem discreteMatrixKernel_isFiniteTransitionKernel (K : Ω₁ → Ω₂ → ℝ≥0∞)
    (hrow : ∀ i, (∑' j, K i j) < ∞) :
    IsFiniteTransitionKernel (discreteMatrixKernel K) := by
  exact fun i ↦ by
    refine ⟨?_⟩
    simpa [discreteMatrixKernel_univ] using hrow i

-- Proof sketch: the explicit formula gives `discreteMatrixKernel K i Set.univ = 1` for every `i`,
-- so each row measure is a probability measure.
/-- Unit row sums make the matrix kernel a Markov kernel. -/
theorem discreteMatrixKernel_isMarkovKernel (K : Ω₁ → Ω₂ → ℝ≥0∞)
    (hrow : ∀ i, ∑' j, K i j = 1) :
    IsMarkovKernel (discreteMatrixKernel K) := by
  refine ⟨fun i ↦ ⟨?_⟩⟩
  simpa [discreteMatrixKernel_univ] using hrow i

-- Proof sketch: the total mass of the `i`th row is the row sum `∑' j, K i j`, so the assumed
-- bound by `1` gives the substochastic estimate rowwise.
/-- Row sums bounded by `1` make the matrix kernel sub-Markov. -/
theorem discreteMatrixKernel_isSubMarkovKernel (K : Ω₁ → Ω₂ → ℝ≥0∞)
    (hrow : ∀ i, ∑' j, K i j ≤ 1) :
    IsSubMarkovKernel (discreteMatrixKernel K) := by
  exact fun i ↦ by
    simpa [discreteMatrixKernel_univ] using hrow i

end ProbabilityTheory

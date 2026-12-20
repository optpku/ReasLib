/-
Source: https://github.com/ShangtongZhang/rl-theory-in-lean
See LICENSES/LeanRLTheory.LICENSE for the MIT terms.
-/

/-
SPDX-License-Identifier: MIT
SPDX-FileCopyrightText: 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
Authors: Shangtong Zhang
-/
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

import ReasLib.Probability.ReinforcementLearning.Defs
import ReasLib.Probability.ReinforcementLearning.Probability.MarkovChain.Defs
import ReasLib.Probability.ReinforcementLearning.Data.Matrix.Stochastic
import ReasLib.Probability.ReinforcementLearning.Probability.Kernel.Basic

/-!
Matrix representation of finite Markov chains and integration under iterated kernels.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory.Kernel ProbabilityTheory Finset NNReal ENNReal Preorder Function StochasticMatrix Filter

namespace ProbabilityTheory.MarkovChain.Finite

/-- The real singleton masses of a probability measure sum to one on a finite space
with measurable singletons. -/
lemma prob_sum_to_one {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (μ : Measure S) [IsProbabilityMeasure μ] :
    ∑ s, (μ {s}).toReal = 1 := by
  change ∑ s, μ.real {s} = 1
  rw [sum_measureReal_singleton (μ := μ) Finset.univ, Finset.coe_univ, probReal_univ]

end ProbabilityTheory.MarkovChain.Finite

namespace MeasureTheory.ProbabilityMeasure

variable {S : Type*} [MeasurableSpace S]

/-- The real vector of singleton masses of a probability measure. -/
noncomputable def toStochasticVector (μ : ProbabilityMeasure S) : S → ℝ :=
  fun s => ((μ : Measure S) {s}).toReal

/-- A coordinate of the probability vector is the real mass of the corresponding singleton. -/
@[simp] theorem toStochasticVector_apply (μ : ProbabilityMeasure S) (s : S) :
    μ.toStochasticVector s = ((μ : Measure S) {s}).toReal :=
  rfl

/-- A probability measure on a finite space with measurable singletons gives a stochastic vector. -/
instance instStochasticVecToStochasticVector [Fintype S] [MeasurableSingletonClass S]
    (μ : ProbabilityMeasure S) : StochasticVec μ.toStochasticVector where
  nonneg _ := ENNReal.toReal_nonneg
  rowsum := ProbabilityTheory.MarkovChain.Finite.prob_sum_to_one (μ : Measure S)

end MeasureTheory.ProbabilityMeasure

namespace StochasticMatrix

variable {ι S : Type*} [MeasurableSpace S]

/-- The real matrix whose row at `i` consists of the singleton masses of the probability law
`rows i`. -/
noncomputable def ofProbabilityRows (rows : ι → ProbabilityMeasure S) : Matrix ι S ℝ :=
  Matrix.of (fun i => (rows i).toStochasticVector)

/-- The entry at row `i` and column `j` is the real mass that `rows i` assigns to `{j}`. -/
@[simp] theorem ofProbabilityRows_apply (rows : ι → ProbabilityMeasure S) (i : ι) (j : S) :
    ofProbabilityRows rows i j = ((rows i : Measure S) {j}).toReal :=
  rfl

/-- A square matrix of probability rows is row stochastic on a finite space
with measurable singletons. -/
instance instRowStochasticOfProbabilityRows [Fintype S] [MeasurableSingletonClass S]
    (rows : S → ProbabilityMeasure S) : RowStochastic (ofProbabilityRows rows) where
  stochastic i := MeasureTheory.ProbabilityMeasure.instStochasticVecToStochasticVector (rows i)

end StochasticMatrix

namespace ProbabilityTheory

namespace MarkovChain

namespace Finite

universe u
variable {S : Type u} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The transition matrix of a homogeneous Markov chain, with starting states as rows
and destination states as columns. -/
noncomputable abbrev kernel_mat (M : HomMarkovChainSpec S) : Matrix S S ℝ :=
  ofProbabilityRows (fun s => ⟨M.kernel s, M.markov_kernel.isProbabilityMeasure s⟩)

/-- The initial probability vector of a homogeneous Markov chain. -/
noncomputable abbrev init_vec (M : HomMarkovChainSpec S) : S → ℝ :=
  M.init.toStochasticVector

omit [Fintype S] [MeasurableSingletonClass S] in
/-- The real one-step probability of reaching `s'` from `s` is the corresponding matrix entry. -/
lemma kernel_apply_eq_mat_apply (M : HomMarkovChainSpec S) (s s' : S) :
    (M.kernel s {s'}).toReal = kernel_mat M s s' :=
  rfl

/-- The initial vector of a finite Markov chain is stochastic. -/
theorem instStochasticVecInit_vec (M : HomMarkovChainSpec S) : StochasticVec (init_vec M) :=
  inferInstance

/-- The transition matrix of a finite Markov chain is row stochastic. -/
instance instRowStochasticKernel_mat (M : HomMarkovChainSpec S) : RowStochastic (kernel_mat M) :=
  StochasticMatrix.instRowStochasticOfProbabilityRows
    (fun s ↦ ⟨M.kernel s, M.markov_kernel.isProbabilityMeasure s⟩)

/-- The real probability of reaching `s'` from `s` in `n` steps is the `(s, s')` entry of
the nth power of the transition matrix. -/
lemma kernel_iter_apply_eq_mat_pow_apply [DecidableEq S]
    (M : HomMarkovChainSpec S) (n : ℕ) (s s' : S) :
    ((M.kernel.iter n s) {s'}).toReal = (kernel_mat M ^ n) s s' := by
  induction n generalizing s s' with
  | zero =>
      rw [iter, Kernel.id_apply, pow_zero, Matrix.one_apply]
      by_cases h : s = s' <;> simp [h]
  | succ n ih =>
      have hMarkov : IsMarkovKernel M.kernel := M.markov_kernel
      have hIter : IsMarkovKernel (M.kernel.iter n) := Kernel.instIsMarkovKernelIter n M.kernel
      rw [iter, Kernel.comp_apply' _ _ _ (measurableSet_singleton _), lintegral_fintype,
        ENNReal.toReal_sum, pow_succ', Matrix.mul_apply]
      · apply Finset.sum_congr rfl
        intro t _
        simp only [ENNReal.toReal_mul, ih, ← kernel_apply_eq_mat_apply]
        exact mul_comm _ _
      · intro t _
        have hIterRow : IsProbabilityMeasure (M.kernel.iter n t) := hIter.isProbabilityMeasure t
        have hStepRow : IsProbabilityMeasure (M.kernel s) := hMarkov.isProbabilityMeasure s
        exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

/-- On a finite state space with measurable singletons, integrating a function against the
`n`-step law from `s` gives the sum weighted by row `s` of the nth transition-matrix power. -/
lemma integral_fintype_kernel_iter
    {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] [CompleteSpace α] [DecidableEq S] {s : S}
    (M : HomMarkovChainSpec S) (n : ℕ) (f : S → α) :
    ∫ t, f t ∂ M.kernel.iter n s = ∑ t, (kernel_mat M ^ n) s t • f t := by
  have hMarkov : IsMarkovKernel M.kernel := M.markov_kernel
  have hIter : IsMarkovKernel (M.kernel.iter n) := Kernel.instIsMarkovKernelIter n M.kernel
  have hRow : IsProbabilityMeasure (M.kernel.iter n s) := hIter.isProbabilityMeasure s
  rw [integral_fintype (Integrable.of_finite : Integrable f (M.kernel.iter n s))]
  simp only [Measure.real_def, kernel_iter_apply_eq_mat_pow_apply]

end Finite

end MarkovChain

end ProbabilityTheory

/-
Source: https://github.com/ShangtongZhang/rl-theory-in-lean
See LICENSES/LeanRLTheory.LICENSE for the MIT terms.
-/

/-
SPDX-License-Identifier: MIT
SPDX-FileCopyrightText: 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
Authors: Shangtong Zhang
-/
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import ReasLib.Probability.ReinforcementLearning.Probability.Kernel.Basic

/-!
# Homogeneous Markov chains

A fixed transition kernel and an initial law specify the sample trajectories of a
homogeneous Markov chain.
-/

open MeasureTheory

namespace ProbabilityTheory

namespace MarkovChain

universe u

/-- A homogeneous Markov chain specification on a measurable state space consists of a fixed
Markov transition kernel and an arbitrary initial probability law. -/
structure HomMarkovChainSpec (S : Type u) [MeasurableSpace S] where
  kernel : Kernel S S
  markov_kernel : IsMarkovKernel kernel
  init : ProbabilityMeasure S

namespace HomMarkovChainSpec

/-- The probability law of the next state when the chain starts a step at `s`. -/
def transitionMeasure {S : Type u} [MeasurableSpace S]
    (M : HomMarkovChainSpec S) (s : S) : ProbabilityMeasure S :=
  ⟨M.kernel s, M.markov_kernel.isProbabilityMeasure s⟩

/-- The underlying measure of the transition law at `s` is the kernel evaluated at `s`. -/
theorem transitionMeasure_toMeasure {S : Type u} [MeasurableSpace S]
    (M : HomMarkovChainSpec S) (s : S) :
    (M.transitionMeasure s : Measure S) = M.kernel s :=
  rfl

end HomMarkovChainSpec

end MarkovChain

end ProbabilityTheory

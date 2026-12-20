/-
Source: https://github.com/ShangtongZhang/rl-theory-in-lean
See LICENSES/LeanRLTheory.LICENSE for the MIT terms.
-/

/-
SPDX-License-Identifier: MIT
SPDX-FileCopyrightText: 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
Authors: Shangtong Zhang
-/
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Probability.Kernel.Composition.Comp
import ReasLib.Probability.Kernel.MeasureComp

/-!
# Iteration of probability kernels

Recursive kernel iterates and their composition laws give probability kernel identities
for conditional expectations and Markov trajectories.
-/

open scoped ProbabilityTheory

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α]

/-- The zeroth iterate is the identity kernel. Each successor iterate composes the preceding
iterate on the right with the original kernel. -/
noncomputable def iter (κ : Kernel α α) : ℕ → Kernel α α
| 0       => Kernel.id
| (n + 1) => ((iter κ) n).comp κ

/-- The recursive iterate of an endokernel equals its natural power under kernel composition. -/
lemma iter_eq_pow (κ : Kernel α α) (n : ℕ) : κ.iter n = κ ^ n := by
  induction n with
  | zero =>
      change (1 : Kernel α α) = κ ^ 0
      rw [pow_zero]
  | succ n ih =>
      change κ.iter n * κ = κ ^ (n + 1)
      rw [ih, pow_succ]

/-- Every natural iterate of a Markov endokernel is a Markov kernel. -/
instance instIsMarkovKernelIter (n : ℕ) (κ : Kernel α α) [IsMarkovKernel κ] :
  IsMarkovKernel (κ.iter n) := by
  rw [iter_eq_pow]
  exact instIsMarkovKernelPow κ n

/-- An endokernel commutes under composition with each of its natural iterates. -/
lemma iter_comm (κ : Kernel α α) (n : ℕ) :
  κ ∘ₖ κ.iter n = κ.iter n ∘ₖ κ := by
  simp only [iter_eq_pow]
  exact (Commute.self_pow κ n).eq

/-- Composing the `m`th and `n`th iterates of an endokernel yields its `(m + n)`th iterate. -/
lemma iter_comp (κ : Kernel α α) (m n : ℕ) :
  (κ.iter m).comp (κ.iter n) = κ.iter (m + n) := by
  simp only [iter_eq_pow]
  exact (Kernel.pow_add κ m n).symm

end ProbabilityTheory.Kernel

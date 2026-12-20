/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import ReasLib.Probability.Process.TimePartition

/-! # Left-point partition sums for pathwise integration -/

@[expose] public section

namespace ProbabilityTheory.PathwiseIto

/-- The left-point partition sum `∑ H_t (X_{t'} - X_t)` on `[0, T]`
along the `n`-th row of an admissible partition sequence `P`. -/
noncomputable def leftPartitionSum
    (H : NNReal → ℝ) (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal)
    [IsAdmissiblePartitionSequence P] (T : NNReal) (n : ℕ) : ℝ :=
  Finset.sum (Finset.range (partitionBoundIndex P n T)) fun k ↦
    H (P n k) * (X (partitionNextPointUpTo P n k T) - X (P n k))

end ProbabilityTheory.PathwiseIto

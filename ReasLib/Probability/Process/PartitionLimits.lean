/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import ReasLib.Probability.Process.PathwiseIntegral

/-!
# Convergence of left-point partition sums

Two predicates describe convergence of the left-point Itô
approximations along an admissible partition sequence. One requires
convergence in measure at each fixed horizon. The other asks for a
single strictly increasing subsequence along which the sums converge
almost surely simultaneously at every horizon.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 25.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace ProbabilityTheory.PathwiseIto

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Along the admissible partition sequence `P`, the left-point sums of `H` against the paths
`X` converge in `μ`-measure to `N T` at each fixed horizon `T`. -/
abbrev TendstoInMeasureAtEachHorizon (μ : Measure Ω) (H : NNReal → Ω → ℝ)
    (X : Ω → ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (N : NNReal → Ω → ℝ) : Prop :=
  ∀ T : NNReal,
    TendstoInMeasure μ
      (fun n ω ↦ partitionPathwiseItoApproximationUpTo (fun t ↦ H t ω) (X ω) P T n)
      atTop (N T)

/-- There is one strictly increasing subsequence of rows of the admissible partition sequence
`P` along which, for `μ`-almost every `ω`, the left-point sums of `H` against `X ω` converge
to `N T ω` simultaneously at every horizon `T`. -/
abbrev HasAEPartitionSubsequence (μ : Measure Ω) (H : NNReal → Ω → ℝ)
    (X : Ω → ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (N : NNReal → Ω → ℝ) : Prop :=
  ∃ φ : ℕ → ℕ,
    StrictMono φ ∧
      ∀ᵐ ω ∂μ, ∀ T : NNReal,
        Tendsto
          (fun n ↦ partitionPathwiseItoApproximationUpTo (fun t ↦ H t ω) (X ω) P T (φ n))
          atTop (𝓝 (N T ω))

end ProbabilityTheory.PathwiseIto

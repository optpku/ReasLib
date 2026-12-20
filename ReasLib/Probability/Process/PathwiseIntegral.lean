/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.PartitionSum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import ReasLib.Probability.Process.TimePartition

/-!
# Scalar pathwise Itô integrals along partitions

For a continuous real integrator, each partition sum multiplies the
integrand at a left endpoint by the path increment up to the next
point or the time horizon. A pathwise Itô integral realization
requires these sums to converge at every horizon along the given
admissible partition sequence. The totalized integral defined by
`limUnder` agrees with any such realization.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 25.
-/

@[expose] public section

open Filter

namespace ProbabilityTheory.PathwiseIto

/-- The left-point partition sum `∑ H_t (X_{t'} - X_t)` on `[0, T]`
along the `n`-th row of an admissible partition sequence `P`. -/
noncomputable def partitionPathwiseItoApproximationUpTo
    (H : NNReal → ℝ) (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal)
    [IsAdmissiblePartitionSequence P] (T : NNReal) (n : ℕ) : ℝ :=
  _root_.ProbabilityTheory.PathwiseIto.leftPartitionSum H X P T n

/-- `HasPathwiseItoIntegralAlong H X P I` means that the left-point
partition sums of `H` against `X` converge pointwise to the chosen realization `I`. -/
def HasPathwiseItoIntegralAlong
    (H : NNReal → ℝ) (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal)
    [IsAdmissiblePartitionSequence P] (I : NNReal → ℝ) : Prop :=
  ∀ T : NNReal,
    Tendsto (partitionPathwiseItoApproximationUpTo H X P T) atTop (nhds (I T))

/-- A pathwise Itô realization yields the defining convergence statement
at each fixed horizon. -/
theorem HasPathwiseItoIntegralAlong.tendsto
    {H : NNReal → ℝ} {X : ContinuousMap NNReal ℝ} {P : ℕ → ℕ → NNReal}
    [IsAdmissiblePartitionSequence P] {I : NNReal → ℝ}
    (hI : HasPathwiseItoIntegralAlong H X P I) (T : NNReal) :
    Tendsto (partitionPathwiseItoApproximationUpTo H X P T) atTop (nhds (I T)) :=
  hI T

/-- The canonical pathwise Itô integral
`pathwiseItoIntegralAlong H X P` is the pointwise `limUnder` realization of the left-point
partition sums. -/
noncomputable def pathwiseItoIntegralAlong
    (H : NNReal → ℝ) (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal)
    [IsAdmissiblePartitionSequence P] : NNReal → ℝ :=
  fun T ↦ limUnder atTop (partitionPathwiseItoApproximationUpTo H X P T)

/-- Any chosen realization of the left-point partition sums agrees with
the canonical `limUnder` integral. -/
theorem HasPathwiseItoIntegralAlong.eq_pathwiseItoIntegralAlong
    {H : NNReal → ℝ} {X : ContinuousMap NNReal ℝ} {P : ℕ → ℕ → NNReal}
    [IsAdmissiblePartitionSequence P] {I : NNReal → ℝ}
    (hI : HasPathwiseItoIntegralAlong H X P I) :
    pathwiseItoIntegralAlong H X P = I := by
  funext T
  simpa [pathwiseItoIntegralAlong] using (hI T).limUnder_eq

end ProbabilityTheory.PathwiseIto

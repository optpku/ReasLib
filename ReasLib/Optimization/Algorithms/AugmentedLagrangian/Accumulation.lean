/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Algorithms.AugmentedLagrangian
public import Mathlib.Order.Filter.Extr

/-!
# Objective comparisons at augmented Lagrangian accumulation points

Suppose each feasible comparison point bounds the objective values at the
next iterates up to an additive error tending to zero. Along any strictly
indexed convergent subsequence of those iterates, continuity of the
objective at the limit and vanishing of the error give the same comparison
at the accumulation point. Its objective value is therefore at most that
of every feasible point.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 10.
-/

@[expose] public section
open Filter

variable {n m : ℕ}

namespace AugmentedLagrangianMethod

/-- The source estimate `(10.4.27)`: every feasible comparison point bounds the objective values
`f(x_(k+1))` from below up to a vanishing error term. -/
def feasibleObjectiveLowerBoundUpToVanishingError
    (method : AugmentedLagrangianMethod n m) : Prop :=
  ∀ x : (EuclideanSpace ℝ (Fin n)), x ∈ method.problem.feasibleSet →
    ∃ r : ℕ → ℝ,
      Tendsto r atTop (nhds 0) ∧
        ∀ k : ℕ,
          method.problem.objective x ≥ method.problem.objective (method.iterate (k + 1)) + r k

/-- Helper for Chapter10 Theorem 10.4.3: the source lower bound `(10.4.27)` passes to the limit
along a convergent subsequence of iterates, so the accumulation point compares below every
feasible objective value. -/
theorem objective_le_of_subseq_of_vanishing_error
    (method : AugmentedLagrangianMethod n m)
    {xStar : (EuclideanSpace ℝ (Fin n))} {φ : ℕ → ℕ}
    (hObjectiveContinuousAt : ContinuousAt method.problem.objective xStar)
    (hφ : StrictMono φ)
    (hxStar : Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar))
    (hLower : method.feasibleObjectiveLowerBoundUpToVanishingError)
    {x : (EuclideanSpace ℝ (Fin n))} (hx : x ∈ method.problem.feasibleSet) :
    method.problem.objective xStar ≤ method.problem.objective x := by
  rcases hLower x hx with ⟨r, hr, hr_le⟩
  -- The subsequence inherits objective convergence from continuity at the accumulation point.
  have hObjectiveSubseq :
      Tendsto
        (fun k : ℕ ↦ method.problem.objective (method.iterate (φ k + 1)))
        atTop
        (nhds (method.problem.objective xStar)) :=
    hObjectiveContinuousAt.tendsto.comp hxStar
  -- The vanishing error term also vanishes after reindexing by the subsequence.
  have hErrorSubseq :
      Tendsto (fun k : ℕ ↦ r (φ k)) atTop (nhds 0) :=
    hr.comp hφ.tendsto_atTop
  have hSumSubseq :
      Tendsto
        (fun k : ℕ ↦ method.problem.objective (method.iterate (φ k + 1)) + r (φ k))
        atTop
        (nhds (method.problem.objective xStar)) := by
    simpa using hObjectiveSubseq.add hErrorSubseq
  have hConst :
      Tendsto (fun _ : ℕ ↦ method.problem.objective x) atTop (nhds (method.problem.objective x)) :=
    tendsto_const_nhds
  have hPointwise :
      ∀ k : ℕ,
        method.problem.objective (method.iterate (φ k + 1)) + r (φ k) ≤
          method.problem.objective x := by
    -- Evaluate the comparison at indices of the convergent subsequence.
    intro k
    exact hr_le (φ k)
  -- Closedness of `≤` lets the stagewise inequality survive in the limit.
  exact le_of_tendsto_of_tendsto' hSumSubseq hConst hPointwise

end AugmentedLagrangianMethod

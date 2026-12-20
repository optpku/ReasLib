/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Topology.ContinuousMap.Ordered
public import ReasLib.Optimization.Constraints.FeasibleSet
public import ReasLib.Optimization.Constraints.Penalty
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Penalty functions for inequality constraints

For a finite family of continuous constraints `g i x ≤ 0`, the nonsmooth penalty sums the
positive parts of the constraint values, while the quadratic penalty sums their squares.
Both define nonnegative continuous functions whose zero set is exactly the feasible set.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 1.
-/

@[expose] public section

namespace ReasLib.Optimization.Constraints

open scoped BigOperators

variable {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι]
variable (constraints : ι → C(X, ℝ))

/-- The quadratic penalty for a finite family of continuous inequality constraints is the
continuous map `x ↦ ∑ j, ((constraints j x)⁺)^2`, where `a⁺ = max a 0`. It vanishes exactly
on the feasible set where every constraint is nonpositive. -/
noncomputable def quadraticPenalty : C(X, ℝ) :=
  ∑ j : ι, ((constraints j)⁺) ^ (2 : ℕ)

/-- Evaluating the quadratic penalty gives the sum of squared positive parts at `x`. -/
@[simp] theorem quadraticPenalty_apply (x : X) :
    quadraticPenalty constraints x = ∑ j : ι, ((constraints j x)⁺) ^ (2 : ℕ) := by
  simp [quadraticPenalty, posPart_def]

/-- The nonsmooth penalty associated to finitely many continuous inequality constraints is the sum
of the positive parts of the constraint violations. -/
noncomputable def nonsmoothPenalty : C(X, ℝ) :=
  ∑ j : ι, (constraints j)⁺

/-- Evaluating the nonsmooth penalty gives the sum of positive parts at `x`. -/
@[simp] theorem nonsmoothPenalty_apply (x : X) :
    nonsmoothPenalty constraints x = ∑ j : ι, (constraints j x)⁺ := by
  simp [nonsmoothPenalty, posPart_def]

/-- The quadratic penalty is a penalty function for the feasible set cut out by the given
continuous inequality constraints. -/
-- Proof sketch: continuity follows from continuity of each constraint, the positive-part map, the
-- squaring map, and finite sums. On the feasible set every positive part vanishes; outside the
-- feasible set some constraint is positive, so the corresponding summand is strictly positive.
instance quadraticPenalty_isPenaltyFunction :
    IsPenaltyFunction (inequality_feasible_set fun j x ↦ constraints j x)
      (quadraticPenalty constraints) := by
  refine ⟨?_, ?_⟩
  · intro x
    rw [quadraticPenalty_apply]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · ext x
    rw [Set.mem_preimage, Set.mem_singleton_iff, mem_inequality_feasible_set, quadraticPenalty_apply]
    constructor
    · intro hx
      refine (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).2 ?_
      intro j _
      rw [posPart_eq_zero.mpr (hx j)]
      simp
    · intro hx j
      have hzero :
          ∀ j ∈ (Finset.univ : Finset ι), ((constraints j x)⁺) ^ (2 : ℕ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hx
      exact posPart_eq_zero.mp <| sq_eq_zero_iff.mp <| hzero j (Finset.mem_univ j)

/-- The nonsmooth penalty is a penalty function for the feasible set cut out by the given
continuous inequality constraints. -/
-- Proof sketch: use continuity of the positive-part map and finite sums. Feasible points make
-- every positive part vanish, while an infeasible point has at least one violated constraint whose
-- positive part contributes a strictly positive summand.
instance nonsmoothPenalty_isPenaltyFunction :
    IsPenaltyFunction (inequality_feasible_set fun j x ↦ constraints j x)
      (nonsmoothPenalty constraints) := by
  refine ⟨?_, ?_⟩
  · intro x
    rw [nonsmoothPenalty_apply]
    exact Finset.sum_nonneg fun _ _ ↦ posPart_nonneg _
  · ext x
    rw [Set.mem_preimage, Set.mem_singleton_iff, mem_inequality_feasible_set, nonsmoothPenalty_apply]
    constructor
    · intro hx
      refine (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ posPart_nonneg _).2 ?_
      intro j _
      exact posPart_eq_zero.mpr (hx j)
    · intro hx j
      have hzero : ∀ j ∈ (Finset.univ : Finset ι), (constraints j x)⁺ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ posPart_nonneg _).mp hx
      exact posPart_eq_zero.mp (hzero j (Finset.mem_univ j))

end ReasLib.Optimization.Constraints

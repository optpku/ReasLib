/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.InteriorPoint
public import ReasLib.Optimization.Constraints.MixedConstraint

/-!
# Mixed-constraint problems from interior-point problems

A Euclidean interior-point problem determines a mixed-constraint problem
with zero equality constraints and the same objective and inequality
functions. Its feasible set is the weak feasible set of the interior-point
problem, where each constraint slack is nonnegative.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 10.3.
-/

@[expose] public section

noncomputable section

namespace InteriorPointPenaltyProblem

open ReasLib.Optimization.Constraints

variable {n m : ℕ}

/-- Forgetting the barrier of a Euclidean interior-point problem preserves its objective and all
`m` inequality constraints, giving a mixed-constraint problem with zero equality constraints. -/
def toMixedConstraintProblem
    (problem : InteriorPointPenaltyProblem (EuclideanSpace ℝ (Fin n)) (Fin m)) :
    MixedConstraintProblem n m where
  eqCount := 0
  eqCount_le := Nat.zero_le m
  objective := problem.objective
  constraint := problem.constraint

/-- The mixed-constraint problem obtained by forgetting the barrier has zero equality constraints. -/
@[simp]
theorem toMixedConstraintProblem_eqCount
    (problem : InteriorPointPenaltyProblem (EuclideanSpace ℝ (Fin n)) (Fin m)) :
    problem.toMixedConstraintProblem.eqCount = 0 :=
  rfl

/-- Forgetting the barrier preserves the objective function. -/
@[simp]
theorem toMixedConstraintProblem_objective
    (problem : InteriorPointPenaltyProblem (EuclideanSpace ℝ (Fin n)) (Fin m)) :
    problem.toMixedConstraintProblem.objective = problem.objective :=
  rfl

/-- Forgetting the barrier preserves the constraint family. -/
@[simp]
theorem toMixedConstraintProblem_constraint
    (problem : InteriorPointPenaltyProblem (EuclideanSpace ℝ (Fin n)) (Fin m)) :
    problem.toMixedConstraintProblem.constraint = problem.constraint :=
  rfl

/-- The feasible set after forgetting the barrier is the original weak-inequality feasible set. -/
theorem toMixedConstraintProblem_feasibleSet
    (problem : InteriorPointPenaltyProblem (EuclideanSpace ℝ (Fin n)) (Fin m)) :
    problem.toMixedConstraintProblem.feasibleSet = problem.feasibleSet := by
  ext x
  simp [MixedConstraintProblem.mem_feasibleSet_iff, mem_feasibleSet_iff,
    toMixedConstraintProblem]

/-- A point is feasible after forgetting the barrier exactly when it satisfies every original
inequality weakly. -/
theorem mem_toMixedConstraintProblem_iff
    (problem : InteriorPointPenaltyProblem (EuclideanSpace ℝ (Fin n)) (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ problem.toMixedConstraintProblem.feasibleSet ↔ x ∈ problem.feasibleSet := by
  rw [toMixedConstraintProblem_feasibleSet]

end InteriorPointPenaltyProblem

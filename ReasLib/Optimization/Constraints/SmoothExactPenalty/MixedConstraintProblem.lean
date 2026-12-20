/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.SmoothExactPenalty
public import ReasLib.Optimization.Problems.StandardConstraintProblem

/-!
# Smooth exact penalties for mixed constraints

This module specializes the linearized smooth exact penalty subproblem to mixed
problems with contiguous equality and inequality index blocks. A field of subproblem
multipliers defines the penalty `f(x) - π(x)ᵀ c(x)`.

The dual objective adds a scaled constraint pairing to half the squared norm of the
stationarity residual. With positive penalty parameter and the specified constraint
derivative, a subproblem multiplier minimizes this objective over multipliers
nonnegative on the inequality block.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 10.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ReasLib.Optimization.Constraints.MixedConstraintProblem

variable {n m : ℕ}

/-- The linearized subproblem multiplier predicate for the contiguous equality and inequality
blocks of the mixed-constraint problem. -/
def IsSmoothExactPenaltySubproblemMultiplier
    (problem : MixedConstraintProblem n m)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m)) : Prop :=
  let P := StandardConstrainedOptimizationProblem.equivMixedConstraintProblem.symm problem
  SmoothExactPenalty.IsSubproblemMultiplier
    P.eqIndices P.ineqIndices g problem.constraintMap gradConstraint σ x π
    P.eqIndices_union_ineqIndices P.eqIndices_disjoint_ineqIndices

/-- The mixed problem multiplier predicate specializes the indexed multiplier predicate to its
contiguous equality and inequality blocks. -/
theorem isSmoothExactPenaltySubproblemMultiplier_iff
    (problem : MixedConstraintProblem n m)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m)) :
    problem.IsSmoothExactPenaltySubproblemMultiplier g gradConstraint σ x π ↔
      SmoothExactPenalty.IsSubproblemMultiplier
        (StandardConstrainedOptimizationProblem.equivMixedConstraintProblem.symm problem).eqIndices
        (StandardConstrainedOptimizationProblem.equivMixedConstraintProblem.symm problem).ineqIndices
        g problem.constraintMap gradConstraint σ x π
        (StandardConstrainedOptimizationProblem.equivMixedConstraintProblem.symm
          problem).eqIndices_union_ineqIndices
        (StandardConstrainedOptimizationProblem.equivMixedConstraintProblem.symm
          problem).eqIndices_disjoint_ineqIndices := Iff.rfl

/-- A selector `π` is a smooth exact penalty multiplier field for `problem` when each `π x`
solves the linearized mixed-constraint subproblem at `x` relative to the canonical equality and
inequality split of `problem`. -/
def IsSmoothExactPenaltyMultiplierField
    (problem : MixedConstraintProblem n m)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ)
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin n), problem.IsSmoothExactPenaltySubproblemMultiplier g gradConstraint σ x (π x)

/-- Unfolding `problem.IsSmoothExactPenaltyMultiplierField g gradConstraint σ π` gives the
pointwise mixed-constraint multiplier requirement. -/
theorem isSmoothExactPenaltyMultiplierField_iff
    (problem : MixedConstraintProblem n m)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ)
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    problem.IsSmoothExactPenaltyMultiplierField g gradConstraint σ π ↔
      ∀ x : EuclideanSpace ℝ (Fin n), problem.IsSmoothExactPenaltySubproblemMultiplier g gradConstraint σ x (π x) :=
  Iff.rfl

/-- For a mixed-constraint problem, the smooth exact penalty is `f(x) − π(x)ᵀ c(x)` when
`π` selects a linearized subproblem multiplier at each point for the contiguous constraint
partition. -/
def smoothExactPenaltyFunction
    (problem : MixedConstraintProblem n m)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ)
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hπ : problem.IsSmoothExactPenaltyMultiplierField g gradConstraint σ π)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let P := StandardConstrainedOptimizationProblem.equivMixedConstraintProblem.symm problem
  SmoothExactPenalty.penaltyOfMultiplierField
    problem.objective P.eqIndices P.ineqIndices g problem.constraintMap
    gradConstraint σ P.eqIndices_union_ineqIndices
    P.eqIndices_disjoint_ineqIndices π hπ x

/-- The mixed problem penalty evaluates to the objective minus the pairing of the selected
multiplier with the constraint values. -/
theorem smoothExactPenaltyFunction_apply
    (problem : MixedConstraintProblem n m)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ)
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hπ : problem.IsSmoothExactPenaltyMultiplierField g gradConstraint σ π)
    (x : EuclideanSpace ℝ (Fin n)) :
    problem.smoothExactPenaltyFunction g gradConstraint σ π hπ x =
      problem.objective x - dotProduct (π x) (problem.constraintMap x) := by
  let P := StandardConstrainedOptimizationProblem.equivMixedConstraintProblem.symm problem
  simpa [smoothExactPenaltyFunction] using
    SmoothExactPenalty.penaltyOfMultiplierField_apply
      problem.objective P.eqIndices P.ineqIndices g problem.constraintMap
      gradConstraint σ P.eqIndices_union_ineqIndices
      P.eqIndices_disjoint_ineqIndices π hπ x

/-- The dual objective of the linearized subproblem formed from the mixed problem’s
constraint-value map. -/
def smoothExactPenaltyDualObjective
    (problem : MixedConstraintProblem n m)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m)) : ℝ :=
  SmoothExactPenalty.dualObjective g problem.constraintMap gradConstraint σ x π

/-- The mixed problem dual objective is the half squared norm of the residual plus the
constraint-value pairing scaled by `σ`. -/
theorem smoothExactPenaltyDualObjective_apply
    (problem : MixedConstraintProblem n m)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m)) :
    problem.smoothExactPenaltyDualObjective g gradConstraint σ x π =
      (1 / 2 : ℝ) * ‖g x - ∑ i : Fin m, π i • gradConstraint i x‖ ^ (2 : ℕ) +
        σ * dotProduct π (problem.constraintMap x) := rfl

/-- The dual objective at `π` is at most its value at every multiplier nonnegative on the
mixed problem’s inequality block. -/
def IsSmoothExactPenaltyDualMinOn
    (problem : MixedConstraintProblem n m)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m)) : Prop :=
  SmoothExactPenalty.IsDualMinOn
    (StandardConstrainedOptimizationProblem.equivMixedConstraintProblem.symm problem).ineqIndices g problem.constraintMap gradConstraint σ x π

/-- The mixed problem dual comparison is the indexed dual comparison on its inequality block. -/
theorem isSmoothExactPenaltyDualMinOn_iff
    (problem : MixedConstraintProblem n m)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m)) :
    problem.IsSmoothExactPenaltyDualMinOn g gradConstraint σ x π ↔
      SmoothExactPenalty.IsDualMinOn
        (StandardConstrainedOptimizationProblem.equivMixedConstraintProblem.symm problem).ineqIndices g problem.constraintMap gradConstraint σ x π := Iff.rfl

/-- For positive `σ` and a gradient matrix representing the derivative at `x`, a linearized
subproblem multiplier for the mixed problem compares below every feasible dual multiplier. -/
theorem smoothExactPenaltyMultiplier_isDualMinOn
    (problem : MixedConstraintProblem n m)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m))
    (hσ : 0 < σ)
    (hgrad : HasFDerivAt problem.constraintMap
      (Matrix.toEuclideanLin
        (SmoothExactPenalty.constraintGradientMatrix gradConstraint x).transpose).toContinuousLinearMap x)
    (hπ : problem.IsSmoothExactPenaltySubproblemMultiplier g gradConstraint σ x π) :
    problem.IsSmoothExactPenaltyDualMinOn g gradConstraint σ x π := by
  let P := StandardConstrainedOptimizationProblem.equivMixedConstraintProblem.symm problem
  simpa [IsSmoothExactPenaltySubproblemMultiplier, IsSmoothExactPenaltyDualMinOn] using
    SmoothExactPenalty.isDualMinOn_of_subproblemMultiplier
      P.eqIndices P.ineqIndices g problem.constraintMap gradConstraint σ x π hσ
      P.eqIndices_union_ineqIndices P.eqIndices_disjoint_ineqIndices
      hgrad hπ

/-- For positive `σ` and the specified derivative of the constraint map, a subproblem
multiplier is a feasible dual minimizer for the mixed problem’s inequality block. -/
theorem smoothExactPenaltyMultiplier_mem_dualSolutions
    (problem : MixedConstraintProblem n m)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m))
    (hσ : 0 < σ)
    (hgrad : HasFDerivAt problem.constraintMap
      (Matrix.toEuclideanLin
        (SmoothExactPenalty.constraintGradientMatrix gradConstraint x).transpose).toContinuousLinearMap x)
    (hπ : problem.IsSmoothExactPenaltySubproblemMultiplier g gradConstraint σ x π) :
    π ∈ constrained_problem_solutions
      (problem.smoothExactPenaltyDualObjective g gradConstraint σ x)
      (SmoothExactPenalty.dualFeasibleSet (StandardConstrainedOptimizationProblem.equivMixedConstraintProblem.symm problem).ineqIndices) :=
  let P := StandardConstrainedOptimizationProblem.equivMixedConstraintProblem.symm problem
  SmoothExactPenalty.mem_dualSolutions_of_subproblemMultiplier
    P.eqIndices P.ineqIndices g problem.constraintMap gradConstraint σ x π hσ
    P.eqIndices_union_ineqIndices P.eqIndices_disjoint_ineqIndices hgrad hπ

end ReasLib.Optimization.Constraints.MixedConstraintProblem

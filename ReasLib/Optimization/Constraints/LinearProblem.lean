/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul

/-!
# Linearly constrained trust-region problems

`LinearTrustRegionProblem` pairs a real objective on Euclidean space with
matrix data for equalities and inequalities. The feasible points satisfy
`Aeqᵀ x = beq` and the componentwise lower bounds `bineq ≤ Aineqᵀ x`.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 13.
-/

@[expose] public section

noncomputable section

variable {n me mi : ℕ}

/-- A linearly constrained problem on `ℝ^n`, with equality constraints
`Aeqᵀ x = beq` and inequality constraints `bineq ≤ Aineqᵀ x`. -/
structure LinearTrustRegionProblem (n me mi : ℕ) where
  objective : EuclideanSpace ℝ (Fin n) → ℝ
  equalityMatrix : Matrix (Fin n) (Fin me) ℝ
  equalityRhs : EuclideanSpace ℝ (Fin me)
  inequalityMatrix : Matrix (Fin n) (Fin mi) ℝ
  inequalityRhs : EuclideanSpace ℝ (Fin mi)

/-- The equality-constraint values `Aeqᵀ x` of a linearly constrained problem. -/
def LinearTrustRegionProblem.equalityValues
    (problem : LinearTrustRegionProblem n me mi) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin me) :=
  let equalityMatrix := problem.equalityMatrix
  WithLp.toLp 2 (equalityMatrix.transpose.mulVec x.ofLp)

/-- The inequality-constraint values `Aineqᵀ x` of a linearly constrained problem. -/
def LinearTrustRegionProblem.inequalityValues
    (problem : LinearTrustRegionProblem n me mi) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin mi) :=
  let inequalityMatrix := problem.inequalityMatrix
  WithLp.toLp 2 (inequalityMatrix.transpose.mulVec x.ofLp)

/-- The feasible set of a linearly constrained problem consists of the points satisfying the
linear equalities exactly and the linear inequalities weakly. -/
def LinearTrustRegionProblem.feasibleSet
    (problem : LinearTrustRegionProblem n me mi) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x |
    problem.equalityValues x = problem.equalityRhs ∧
      ∀ i : Fin mi, problem.inequalityRhs i ≤ problem.inequalityValues x i}

namespace LinearTrustRegionProblem

/-- Unfolding `problem.feasibleSet` gives the coordinatewise equality and inequality
constraints. -/
theorem mem_feasibleSet_iff
    (problem : LinearTrustRegionProblem n me mi) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ problem.feasibleSet ↔
      problem.equalityValues x = problem.equalityRhs ∧
        ∀ i : Fin mi, problem.inequalityRhs i ≤ problem.inequalityValues x i :=
  Iff.rfl

end LinearTrustRegionProblem

end

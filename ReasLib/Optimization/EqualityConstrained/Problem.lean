/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.MixedConstraint
public import ReasLib.Optimization.EqualityConstrained.QuadraticKKT
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.Matrix.Block

/-!
# Nonlinear problems with equality constraints

An equality-constrained problem consists of an objective and a finite family
of constraints whose simultaneous zeros form the feasible set. The module
constructs the Lagrangian, constraint linearization, and gradient matrix,
and assembles the block KKT matrix for a Lagrange–Newton step. A KKT pair
combines feasibility with Lagrangian stationarity. The conversion to a mixed
problem with an empty inequality block preserves feasibility.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 12.1.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open ReasLib.Optimization.Constraints

variable {n m : ℕ}

/-- An equality-constrained nonlinear optimization problem with objective `f : ℝ^n → ℝ` and
constraint map `c : ℝ^n → ℝ^m`, written componentwise as `constraint i x = c_i(x)`. -/
structure EqualityConstrainedProblem (n m : ℕ) where
  objective : EuclideanSpace ℝ (Fin n) → ℝ
  constraint : Fin m → EuclideanSpace ℝ (Fin n) → ℝ

namespace EqualityConstrainedProblem

/-- The constraint vector `c(x)` with coordinates `c_i(x)`. -/
def constraintVector
    (problem : EqualityConstrainedProblem n m) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  dual_constraint_vector problem.constraint x

/-- The `i`-th coordinate of `problem.constraintVector x` is `problem.constraint i x`. -/
@[simp] theorem constraintVector_apply
    (problem : EqualityConstrainedProblem n m) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    problem.constraintVector x i = problem.constraint i x :=
  dual_constraint_vector_apply problem.constraint x i

/-- The feasible set of an equality-constrained problem consists of the points where the
constraint vector vanishes. -/
def feasibleSet (problem : EqualityConstrainedProblem n m) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | problem.constraintVector x = 0}

/-- Membership in `problem.feasibleSet` is exactly the vanishing of every constraint
component. -/
@[simp] theorem mem_feasibleSet_iff
    (problem : EqualityConstrainedProblem n m) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ problem.feasibleSet ↔
      ∀ i : Fin m, problem.constraint i x = 0 := by
  constructor
  · intro hx i
    have hxi : problem.constraintVector x i = 0 := by
      exact congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hx
    simpa [constraintVector_apply] using hxi
  · intro hx
    change problem.constraintVector x = 0
    ext i
    simpa [constraintVector_apply] using hx i

/-- View the problem as a mixed-constraint problem by putting every constraint in the equality
block and preserving the objective and constraint family. -/
@[reducible] def toMixedConstraintProblem
    (problem : EqualityConstrainedProblem n m) : MixedConstraintProblem n m where
  eqCount := m
  eqCount_le := le_rfl
  objective := problem.objective
  constraint := problem.constraint

/-- The all-equalities conversion preserves the constraint vector. -/
@[simp] theorem toMixedConstraintProblem_constraintMap
    (problem : EqualityConstrainedProblem n m) (x : EuclideanSpace ℝ (Fin n)) :
    problem.toMixedConstraintProblem.constraintMap x = problem.constraintVector x :=
  rfl

/-- With every constraint in the equality block, the signed violation vector equals the
constraint vector. -/
@[simp] theorem toMixedConstraintProblem_constraintViolation
    (problem : EqualityConstrainedProblem n m) (x : EuclideanSpace ℝ (Fin n)) :
    problem.toMixedConstraintProblem.constraintViolation x = problem.constraintVector x := by
  rw [MixedConstraintProblem.constraintViolation_eq]
  ext i
  simp [i.isLt]

/-- A point is feasible for the all-equalities mixed problem exactly when it is feasible
for the original equality-constrained problem. -/
@[simp] theorem mem_toMixedConstraintProblem_iff
    (problem : EqualityConstrainedProblem n m) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ problem.toMixedConstraintProblem.feasibleSet ↔ x ∈ problem.feasibleSet := by
  rw [MixedConstraintProblem.mem_iff_constraintViolation_eq_zero,
    toMixedConstraintProblem_constraintViolation]
  rfl

/-- The Lagrangian `L(x, λ) = f(x) - ∑ i, λ_i c_i(x)` attached to `problem`. -/
def lagrangian
    (problem : EqualityConstrainedProblem n m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  problem.objective x - ∑ i : Fin m, lam i * problem.constraint i x

/-- Unfolding `problem.lagrangian x lam` gives the finite-sum Lagrangian formula
`f(x) - ∑ i, λ_i c_i(x)`. -/
theorem lagrangian_eq
    (problem : EqualityConstrainedProblem n m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) :
    problem.lagrangian x lam =
      problem.objective x - ∑ i : Fin m, lam i * problem.constraint i x := rfl

/-- The linearized `i`-th equality constraint `c_i(x) + ∇ c_i(x)ᵀ d`. -/
def constraintLinearization
    (problem : EqualityConstrainedProblem n m) (x d : EuclideanSpace ℝ (Fin n)) (i : Fin m) : ℝ :=
  problem.constraint i x +
    dotProduct d.ofLp (gradient (problem.constraint i) x).ofLp

/-- Unfolding `problem.constraintLinearization x d i` gives the linearized equality
constraint formula `c_i(x) + ∇ c_i(x)ᵀ d`. -/
theorem constraintLinearization_eq
    (problem : EqualityConstrainedProblem n m) (x d : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    problem.constraintLinearization x d i =
      problem.constraint i x +
        dotProduct d.ofLp (gradient (problem.constraint i) x).ofLp := rfl

/-- The multiplier-weighted constraint-gradient combination
`∑ i, λ_i • ∇ c_i(x)`. -/
def constraintGradientCombination
    (problem : EqualityConstrainedProblem n m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin m, lam i • gradient (problem.constraint i) x

/-- Unfolding `problem.constraintGradientCombination x lam` gives the finite-sum gradient
combination `∑ i, λ_i • ∇ c_i(x)`. -/
theorem constraintGradientCombination_eq
    (problem : EqualityConstrainedProblem n m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) :
    problem.constraintGradientCombination x lam =
      ∑ i : Fin m, lam i • gradient (problem.constraint i) x := rfl

/-- The matrix `A(x)` whose `j`-th column is `∇ c_j(x)`. -/
def constraintGradientMatrix
    (problem : EqualityConstrainedProblem n m) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin m) ℝ :=
  fun row col ↦ (gradient (problem.constraint col) x) row

/-- The `(row, col)` entry of `problem.constraintGradientMatrix x` is the `row`-th coordinate
of `∇ c_col(x)`. -/
theorem constraintGradientMatrix_apply
    (problem : EqualityConstrainedProblem n m) (x : EuclideanSpace ℝ (Fin n))
    (row : Fin n) (col : Fin m) :
    problem.constraintGradientMatrix x row col =
      (gradient (problem.constraint col) x) row := rfl

/-- The KKT matrix at `x` with Hessian approximation `W`, namely
`[[W, -A(x)], [-(A(x))ᵀ, 0]]`. -/
def lagrangeNewtonKKTMatrix
    (problem : EqualityConstrainedProblem n m) (x : EuclideanSpace ℝ (Fin n))
    (hessianApprox : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Sum (Fin n) (Fin m)) (Sum (Fin n) (Fin m)) ℝ :=
  kktMatrix hessianApprox (problem.constraintGradientMatrix x)

/-- Unfolding `problem.lagrangeNewtonKKTMatrix x hessianApprox` gives the block matrix
`[[W, -A(x)], [-(A(x))ᵀ, 0]]`. -/
theorem lagrangeNewtonKKTMatrix_eq
    (problem : EqualityConstrainedProblem n m) (x : EuclideanSpace ℝ (Fin n))
    (hessianApprox : Matrix (Fin n) (Fin n) ℝ) :
    problem.lagrangeNewtonKKTMatrix x hessianApprox =
      Matrix.fromBlocks
        hessianApprox
        (-problem.constraintGradientMatrix x)
        (-(problem.constraintGradientMatrix x).transpose)
        0 :=
  kktMatrix_eq hessianApprox (problem.constraintGradientMatrix x)

/-- A point `xStar` with multiplier `lamStar` is a KKT point of the equality-constrained problem
when `xStar` is feasible and the Lagrangian is stationary at `xStar`. -/
structure IsKKTPoint
    (problem : EqualityConstrainedProblem n m) (xStar : EuclideanSpace ℝ (Fin n))
    (lamStar : EuclideanSpace ℝ (Fin m)) :
    Prop where
  feasible : xStar ∈ problem.feasibleSet
  stationarity :
    gradient (fun x : EuclideanSpace ℝ (Fin n) ↦ problem.lagrangian x lamStar) xStar = 0

/-- Certify a point `xStar` and multiplier `lamStar` as a KKT pair when every equality
constraint vanishes at `xStar` and the Lagrangian gradient vanishes there. -/
def IsKKTPoint.ofConstraintEqZero
    {problem : EqualityConstrainedProblem n m} {xStar : EuclideanSpace ℝ (Fin n)}
    {lamStar : EuclideanSpace ℝ (Fin m)}
    (hConstraint : ∀ i : Fin m, problem.constraint i xStar = 0)
    (hStationarity :
      gradient (fun x : EuclideanSpace ℝ (Fin n) ↦ problem.lagrangian x lamStar) xStar = 0) :
    IsKKTPoint problem xStar lamStar where
  feasible := (problem.mem_feasibleSet_iff xStar).2 hConstraint
  stationarity := hStationarity

/-- Unfolding `problem.IsKKTPoint xStar lamStar` gives feasibility together with Lagrangian
stationarity at `xStar`. -/
theorem isKKTPoint_iff
    (problem : EqualityConstrainedProblem n m) (xStar : EuclideanSpace ℝ (Fin n))
    (lamStar : EuclideanSpace ℝ (Fin m)) :
    EqualityConstrainedProblem.IsKKTPoint problem xStar lamStar ↔
      xStar ∈ problem.feasibleSet ∧
        gradient (fun x : EuclideanSpace ℝ (Fin n) ↦ problem.lagrangian x lamStar) xStar = 0 := by
  constructor
  · intro h
    exact ⟨h.feasible, h.stationarity⟩
  · rintro ⟨h_feasible, h_stationarity⟩
    exact ⟨h_feasible, h_stationarity⟩

end EqualityConstrainedProblem

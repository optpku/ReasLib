/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.MixedConstraint
public import ReasLib.Optimization.Problems.IndexedConstraintProblem
public import ReasLib.Order.Minimizer
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Standard constrained optimization problems

A finite family of real constraint functions is divided at `eqCount`. The
initial block must vanish, and the remaining constraints must be nonnegative.
The model gives an indexed feasible set and is equivalent to the Euclidean
mixed-constraint model, with feasibility and minimizers preserved by the
coordinate identification.

Predicates on the same data distinguish unconstrained and equality-constrained
problems, affine objectives and constraints, and quadratic programs.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 8.
-/

@[expose] public section

/-- A standard constrained optimization problem on real coordinate vectors consists of an objective
and a family of constraints with a bounded cut `eqCount ≤ m`. Constraints before the cut are
equalities and the remaining constraints are nonnegativity inequalities. -/
structure StandardConstrainedOptimizationProblem (n m : ℕ) where
  eqCount : ℕ
  eqCount_le : eqCount ≤ m
  objective : (Fin n → ℝ) → ℝ
  constraint : Fin m → (Fin n → ℝ) → ℝ

namespace StandardConstrainedOptimizationProblem

variable {n m : ℕ}

/-- The equality-constraint index set `E` is the initial segment `0, ..., eqCount - 1` of
`Fin m` in zero-based indexing. -/
def eqIndices (P : StandardConstrainedOptimizationProblem n m) : Set (Fin m) :=
  {i | i.1 < P.eqCount}

/-- The inequality-constraint index set `I` is the final segment `eqCount, ..., m - 1` of
`Fin m` in zero-based indexing. -/
def ineqIndices (P : StandardConstrainedOptimizationProblem n m) : Set (Fin m) :=
  {i | P.eqCount ≤ i.1}

/-- Membership in `eqIndices` means that the zero-based index lies before `eqCount`. -/
theorem mem_eqIndices_iff (P : StandardConstrainedOptimizationProblem n m) (i : Fin m) :
    i ∈ P.eqIndices ↔ i.1 < P.eqCount :=
  Iff.rfl

/-- Membership in `ineqIndices` means that the zero-based index lies at or after `eqCount`. -/
theorem mem_ineqIndices_iff (P : StandardConstrainedOptimizationProblem n m) (i : Fin m) :
    i ∈ P.ineqIndices ↔ P.eqCount ≤ i.1 :=
  Iff.rfl

/-- The equality and inequality blocks together contain every constraint index. -/
theorem eqIndices_union_ineqIndices (P : StandardConstrainedOptimizationProblem n m) :
    P.eqIndices ∪ P.ineqIndices = Set.univ := by
  ext i
  simp [eqIndices, ineqIndices, Nat.lt_or_ge]

/-- The equality and inequality index sets are disjoint. -/
theorem eqIndices_disjoint_ineqIndices (P : StandardConstrainedOptimizationProblem n m) :
    Disjoint P.eqIndices P.ineqIndices := by
  exact Set.disjoint_left.mpr fun _ hiEq hiIneq ↦ Nat.not_lt_of_ge hiIneq hiEq

/-- Keep the objective and constraint family and use the two contiguous blocks as an indexed
partition. -/
def toIndexedProblem (P : StandardConstrainedOptimizationProblem n m) :
    ReasLib.IndexedConstraintProblem (Fin m) (Fin n → ℝ) P.eqIndices P.ineqIndices :=
  .ofConstraints P.objective P.constraint
    P.eqIndices_union_ineqIndices P.eqIndices_disjoint_ineqIndices

/-- Raw-coordinate problems and Euclidean mixed constraint problems are equivalent via coordinate
transport of the objective and every constraint, with the same bounded cut. -/
def equivMixedConstraintProblem :
    StandardConstrainedOptimizationProblem n m ≃
      ReasLib.Optimization.Constraints.MixedConstraintProblem n m where
  toFun P :=
    { eqCount := P.eqCount
      eqCount_le := P.eqCount_le
      objective := fun x ↦ P.objective (WithLp.ofLp x)
      constraint := fun i x ↦ P.constraint i (WithLp.ofLp x) }
  invFun P :=
    { eqCount := P.eqCount
      eqCount_le := P.eqCount_le
      objective := fun x ↦ P.objective (WithLp.toLp 2 x)
      constraint := fun i x ↦ P.constraint i (WithLp.toLp 2 x) }
  left_inv P := by cases P; rfl
  right_inv P := by cases P; rfl

/-- The feasible set consists of the points satisfying every equality constraint exactly and every
inequality constraint weakly. -/
abbrev feasibleSet (P : StandardConstrainedOptimizationProblem n m) : Set (Fin n → ℝ) :=
  P.toIndexedProblem.toMinimizationProblem.feasibleSet

/-- The membership operation tests whether a point belongs to the problem's feasible set. -/
@[implicit_reducible]
def membership : Membership (Fin n → ℝ) (StandardConstrainedOptimizationProblem n m) where
  mem P x := x ∈ P.feasibleSet

/-- Membership in the feasible set is equivalent to satisfying the defining equality and
inequality constraints. -/
theorem mem_feasibleSet_iff
    (P : StandardConstrainedOptimizationProblem n m) (x : Fin n → ℝ) :
    x ∈ P.feasibleSet ↔
      (∀ i ∈ P.eqIndices, P.constraint i x = 0) ∧
        ∀ i ∈ P.ineqIndices, 0 ≤ P.constraint i x :=
  P.toIndexedProblem.mem_feasibleSet_iff x

end StandardConstrainedOptimizationProblem

namespace ReasLib.Optimization.Constraints.MixedConstraintProblem

variable {n m : ℕ}

/-- A Euclidean point is feasible for a mixed constraint problem exactly when its coordinate
vector is feasible for the corresponding coordinate problem. -/
theorem mem_coordinateFeasibleSet_iff (P : MixedConstraintProblem n m)
    (x : EuclideanSpace ℝ (Fin n)) :
    x.ofLp ∈ (StandardConstrainedOptimizationProblem.equivMixedConstraintProblem.symm P).feasibleSet ↔
      x ∈ P.feasibleSet := by
  rw [StandardConstrainedOptimizationProblem.mem_feasibleSet_iff, P.mem_feasibleSet_iff]
  rfl

/-- A coordinate vector solves the transported mixed constraint problem exactly when the original
Euclidean point is feasible and minimizes the objective on the Euclidean feasible set. -/
theorem mem_coordinateSolutions_iff (P : MixedConstraintProblem n m)
    (x : EuclideanSpace ℝ (Fin n)) :
    let Q := StandardConstrainedOptimizationProblem.equivMixedConstraintProblem.symm P
    x.ofLp ∈ constrained_problem_solutions Q.objective Q.feasibleSet ↔
      x ∈ P.feasibleSet ∧ IsMinOn P.objective P.feasibleSet x := by
  dsimp only
  rw [mem_constrained_problem_solutions_iff, P.mem_coordinateFeasibleSet_iff x,
    and_congr_right_iff]
  intro _
  rw [isMinOn_iff, isMinOn_iff]
  constructor
  · intro h y hy
    have hle := h y.ofLp ((P.mem_coordinateFeasibleSet_iff y).2 hy)
    change P.objective (WithLp.toLp 2 x.ofLp) ≤ P.objective (WithLp.toLp 2 y.ofLp) at hle
    simpa only [WithLp.toLp_ofLp] using hle
  · intro h y hy
    have hy' : WithLp.toLp 2 y ∈ P.feasibleSet :=
      (P.mem_coordinateFeasibleSet_iff (WithLp.toLp 2 y)).1 (by
        simpa only [WithLp.ofLp_toLp] using hy)
    change P.objective (WithLp.toLp 2 x.ofLp) ≤ P.objective (WithLp.toLp 2 y)
    simpa only [WithLp.toLp_ofLp] using h (WithLp.toLp 2 y) hy'

end ReasLib.Optimization.Constraints.MixedConstraintProblem

namespace StandardConstrainedOptimizationProblem

variable {n m : ℕ}

/-- A standard constrained optimization problem is unconstrained when it has zero constraints. -/
def IsUnconstrained (_ : StandardConstrainedOptimizationProblem n m) : Prop :=
  m = 0

/-- `IsUnconstrained` unfolds to the condition `m = 0`. -/
theorem isUnconstrained_iff (P : StandardConstrainedOptimizationProblem n m) :
    P.IsUnconstrained ↔ m = 0 :=
  Iff.rfl

/-- A standard constrained optimization problem has an affine objective when its objective is of
the form `x ↦ aᵀ x + b`. -/
def HasAffineObjective (P : StandardConstrainedOptimizationProblem n m) : Prop :=
  ∃ f : (Fin n → ℝ) →ᵃ[ℝ] ℝ, P.objective = f

/-- `HasAffineObjective` means that the objective is represented by an affine map. -/
theorem hasAffineObjective_iff (P : StandardConstrainedOptimizationProblem n m) :
    P.HasAffineObjective ↔ ∃ f : (Fin n → ℝ) →ᵃ[ℝ] ℝ, P.objective = f :=
  Iff.rfl

/-- A problem is equality constrained when all constraints are equalities and at least one
constraint is present. -/
def IsEqualityConstrained (P : StandardConstrainedOptimizationProblem n m) : Prop :=
  P.eqCount = m ∧ m ≠ 0

/-- Equality constrained means the equality block contains all indices and is nonempty. -/
theorem isEqualityConstrained_iff (P : StandardConstrainedOptimizationProblem n m) :
    P.IsEqualityConstrained ↔ P.eqCount = m ∧ m ≠ 0 :=
  Iff.rfl

/-- A standard problem is linearly constrained when
every constraint function is affine, i.e. of the form `x ↦ aᵀ x + b`. -/
def IsLinearlyConstrained (P : StandardConstrainedOptimizationProblem n m) : Prop :=
  ∀ i, ∃ c : (Fin n → ℝ) →ᵃ[ℝ] ℝ, P.constraint i = c

/-- `IsLinearlyConstrained` means that each constraint function is represented by an affine map. -/
theorem isLinearlyConstrained_iff (P : StandardConstrainedOptimizationProblem n m) :
    P.IsLinearlyConstrained ↔ ∀ i, ∃ c : (Fin n → ℝ) →ᵃ[ℝ] ℝ, P.constraint i = c :=
  Iff.rfl

/-- A standard problem is nonlinear if its objective and constraint functions are not all affine. -/
def IsNonlinearProgramming (P : StandardConstrainedOptimizationProblem n m) : Prop :=
  ¬ (P.HasAffineObjective ∧ P.IsLinearlyConstrained)

/-- `IsNonlinearProgramming` unfolds to the negation of simultaneous affine objective and affine
constraint representations. -/
theorem isNonlinearProgramming_iff (P : StandardConstrainedOptimizationProblem n m) :
    P.IsNonlinearProgramming ↔
      ¬ ((∃ f : (Fin n → ℝ) →ᵃ[ℝ] ℝ, P.objective = f) ∧
          ∀ i, ∃ c : (Fin n → ℝ) →ᵃ[ℝ] ℝ, P.constraint i = c) := by
  simp [IsNonlinearProgramming, HasAffineObjective, IsLinearlyConstrained]

/-- A problem has a quadratic objective when its objective is represented by a matrix quadratic
expression `x ↦ (1 / 2) * xᵀ G x + bᵀ x + c`. -/
def HasQuadraticObjective (P : StandardConstrainedOptimizationProblem n m) : Prop :=
  ∃ G : Matrix (Fin n) (Fin n) ℝ, ∃ b : Fin n → ℝ, ∃ c : ℝ,
    P.objective = fun x ↦ (1 / 2 : ℝ) * dotProduct x (G.mulVec x) + dotProduct b x + c

/-- `HasQuadraticObjective` unfolds to the existence of a matrix/vector/scalar quadratic model. -/
theorem hasQuadraticObjective_iff (P : StandardConstrainedOptimizationProblem n m) :
    P.HasQuadraticObjective ↔
      ∃ G : Matrix (Fin n) (Fin n) ℝ, ∃ b : Fin n → ℝ, ∃ c : ℝ,
        P.objective = fun x ↦ (1 / 2 : ℝ) * dotProduct x (G.mulVec x) + dotProduct b x + c :=
  Iff.rfl

/-- A quadratic programming problem has a quadratic objective and affine constraints. -/
def IsQuadraticProgramming (P : StandardConstrainedOptimizationProblem n m) : Prop :=
  P.IsLinearlyConstrained ∧ P.HasQuadraticObjective

/-- A problem is a quadratic program exactly when it has linear constraints and a quadratic
objective. -/
theorem isQuadraticProgramming_iff (P : StandardConstrainedOptimizationProblem n m) :
    P.IsQuadraticProgramming ↔ P.IsLinearlyConstrained ∧ P.HasQuadraticObjective :=
  Iff.rfl

end StandardConstrainedOptimizationProblem

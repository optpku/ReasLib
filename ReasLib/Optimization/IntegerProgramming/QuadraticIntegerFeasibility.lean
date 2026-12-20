/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.Decision
public import ReasLib.Optimization.Problems.Computational
public import ReasLib.InformationTheory.EncodingSize
public import Mathlib.Data.Nat.Bits
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.List.Basic

/-!
# Quadratic integer feasibility

A code records the number of integer variables and a finite list of
polynomials of degree at most two, represented by constant, linear,
and quadratic terms. A well-formed code is feasible when an integer
assignment makes every polynomial nonpositive.

The module defines the decision problem and its input size, and shows
that an equation can be encoded by imposing both signs of its polynomial
as inequalities.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 1.3.3.
-/

@[expose] public section

namespace QuadraticIntegerFeasibility

/-- A coded linear monomial consists of a variable index together with its integer coefficient. -/
structure LinearTerm where
  index : ℕ
  coefficient : ℤ

namespace LinearTerm

/-- Build a coded linear monomial from its variable index and coefficient. -/
def ofData (index : ℕ) (coefficient : ℤ) : LinearTerm where
  index := index
  coefficient := coefficient

/-- The variable index of `LinearTerm.ofData index coefficient` is `index`. -/
theorem ofData_index (index : ℕ) (coefficient : ℤ) :
    (ofData index coefficient).index = index :=
  rfl

/-- The coefficient of `LinearTerm.ofData index coefficient` is `coefficient`. -/
theorem ofData_coefficient (index : ℕ) (coefficient : ℤ) :
    (ofData index coefficient).coefficient = coefficient :=
  rfl

end LinearTerm

/-- A coded quadratic monomial consists of two variable indices together with their integer
coefficient. -/
structure QuadraticTerm where
  leftIndex : ℕ
  rightIndex : ℕ
  coefficient : ℤ

namespace QuadraticTerm

/-- Build a coded quadratic monomial from its two variable indices and coefficient. -/
def ofData (leftIndex rightIndex : ℕ) (coefficient : ℤ) : QuadraticTerm where
  leftIndex := leftIndex
  rightIndex := rightIndex
  coefficient := coefficient

/-- The left variable index of `QuadraticTerm.ofData i j coefficient` is `i`. -/
theorem ofData_leftIndex (i j : ℕ) (coefficient : ℤ) :
    (ofData i j coefficient).leftIndex = i :=
  rfl

/-- The right variable index of `QuadraticTerm.ofData i j coefficient` is `j`. -/
theorem ofData_rightIndex (i j : ℕ) (coefficient : ℤ) :
    (ofData i j coefficient).rightIndex = j :=
  rfl

/-- The coefficient of `QuadraticTerm.ofData i j coefficient` is `coefficient`. -/
theorem ofData_coefficient (i j : ℕ) (coefficient : ℤ) :
    (ofData i j coefficient).coefficient = coefficient :=
  rfl

end QuadraticTerm

/-- A quadratic inequality over `x₁, ..., xₙ` is coded by an integer constant term, a finite list
of linear monomials with integer coefficients, and a finite list of quadratic monomials with
integer coefficients. -/
structure Constraint where
  constant : ℤ
  linearTerms : List LinearTerm
  quadraticTerms : List QuadraticTerm

namespace Constraint

/-- Build a coded quadratic inequality from its constant, linear terms, and quadratic terms. -/
def ofData (constant : ℤ) (linearTerms : List LinearTerm)
    (quadraticTerms : List QuadraticTerm) : Constraint where
  constant := constant
  linearTerms := linearTerms
  quadraticTerms := quadraticTerms

/-- The constant term of `Constraint.ofData constant linearTerms quadraticTerms` is `constant`. -/
theorem ofData_constant (constant : ℤ) (linearTerms : List LinearTerm)
    (quadraticTerms : List QuadraticTerm) :
    (ofData constant linearTerms quadraticTerms).constant = constant :=
  rfl

/-- The linear terms of `Constraint.ofData constant linearTerms quadraticTerms` are
`linearTerms`. -/
theorem ofData_linearTerms (constant : ℤ) (linearTerms : List LinearTerm)
    (quadraticTerms : List QuadraticTerm) :
    (ofData constant linearTerms quadraticTerms).linearTerms = linearTerms :=
  rfl

/-- The quadratic terms of `Constraint.ofData constant linearTerms quadraticTerms` are
`quadraticTerms`. -/
theorem ofData_quadraticTerms (constant : ℤ) (linearTerms : List LinearTerm)
    (quadraticTerms : List QuadraticTerm) :
    (ofData constant linearTerms quadraticTerms).quadraticTerms = quadraticTerms :=
  rfl

end Constraint

/-- A coded quadratically constrained integer feasibility instance consists of a declared number of
variables together with a finite list of quadratic inequalities in those variables. -/
structure Code where
  variableCount : ℕ
  constraints : List Constraint

namespace Code

/-- Build a coded quadratically constrained integer feasibility instance from its declared number of
variables and finite list of quadratic inequalities. -/
def ofData (variableCount : ℕ) (constraints : List Constraint) : Code where
  variableCount := variableCount
  constraints := constraints

/-- The declared variable count of `Code.ofData variableCount constraints` is `variableCount`. -/
theorem ofData_variableCount (variableCount : ℕ) (constraints : List Constraint) :
    (ofData variableCount constraints).variableCount = variableCount :=
  rfl

/-- The coded quadratic inequalities of `Code.ofData variableCount constraints` are
`constraints`. -/
theorem ofData_constraints (variableCount : ℕ) (constraints : List Constraint) :
    (ofData variableCount constraints).constraints = constraints :=
  rfl

end Code

/-- The encoding size of a coded quadratically constrained integer feasibility instance is the
binary length of the declared variable count together with the entrywise encoding contribution of
every constant term, variable index, and coefficient appearing in the listed inequalities. -/
def encodingSize (code : Code) : ℕ :=
  Nat.size code.variableCount +
    code.constraints.foldl
      (fun acc constraint ↦
        acc + EncodingSize.integer constraint.constant +
          constraint.linearTerms.foldl
            (fun termAcc term ↦
              termAcc + Nat.size term.index + EncodingSize.integer term.coefficient)
            0 +
          constraint.quadraticTerms.foldl
            (fun termAcc term ↦
              termAcc + Nat.size term.leftIndex + Nat.size term.rightIndex +
                EncodingSize.integer term.coefficient)
            0)
      0

/-- Expanding `encodingSize` yields the declared variable-count contribution together with the
entrywise encoding contributions of the listed linear and quadratic monomials. -/
theorem encodingSize_eq (code : Code) :
    encodingSize code =
      Nat.size code.variableCount +
        code.constraints.foldl
          (fun acc constraint ↦
            acc + EncodingSize.integer constraint.constant +
              constraint.linearTerms.foldl
                (fun termAcc term ↦
                  termAcc + Nat.size term.index + EncodingSize.integer term.coefficient)
                0 +
              constraint.quadraticTerms.foldl
                (fun termAcc term ↦
                  termAcc + Nat.size term.leftIndex + Nat.size term.rightIndex +
                    EncodingSize.integer term.coefficient)
                0)
          0 :=
  rfl

/-- Evaluate one coded quadratic inequality on an integral assignment. -/
def evalConstraint (constraint : Constraint) (assignment : List ℤ) : ℤ :=
  constraint.constant +
    constraint.linearTerms.foldl
      (fun acc term ↦ acc + term.coefficient * assignment.getD term.index 0)
      0 +
    constraint.quadraticTerms.foldl
      (fun acc term ↦
        acc + term.coefficient * assignment.getD term.leftIndex 0 *
          assignment.getD term.rightIndex 0)
      0

/-- Expanding `evalConstraint` adds the constant, linear, and quadratic contributions of the coded
inequality. -/
theorem evalConstraint_def (constraint : Constraint) (assignment : List ℤ) :
    evalConstraint constraint assignment =
      constraint.constant +
        constraint.linearTerms.foldl
          (fun acc term ↦ acc + term.coefficient * assignment.getD term.index 0)
          0 +
        constraint.quadraticTerms.foldl
          (fun acc term ↦
            acc + term.coefficient * assignment.getD term.leftIndex 0 *
              assignment.getD term.rightIndex 0)
          0 :=
  rfl

/-- A coded system is well formed when it contains at least one quadratic inequality; the variable
bound side conditions are expressed by requiring every coded variable index to lie in
`x₁, ..., xₙ`. -/
def wellFormed (code : Code) : Prop :=
  0 < code.variableCount ∧
    code.constraints ≠ [] ∧
    (∀ constraint ∈ code.constraints,
      ∀ term ∈ constraint.linearTerms, term.index < code.variableCount) ∧
    (∀ constraint ∈ code.constraints,
      ∀ term ∈ constraint.quadraticTerms,
        term.leftIndex < code.variableCount ∧ term.rightIndex < code.variableCount)

/-- Expanding `wellFormed` recovers the source side condition that the finite family of quadratic
inequalities is nonempty, the variable count is positive, and every coded variable index lies in
the declared range. -/
theorem wellFormed_iff (code : Code) :
    wellFormed code ↔
      0 < code.variableCount ∧
        code.constraints ≠ [] ∧
        (∀ constraint ∈ code.constraints,
          ∀ term ∈ constraint.linearTerms, term.index < code.variableCount) ∧
        (∀ constraint ∈ code.constraints,
          ∀ term ∈ constraint.quadraticTerms,
            term.leftIndex < code.variableCount ∧ term.rightIndex < code.variableCount) :=
  Iff.rfl

/-- A coded quadratically constrained integer feasibility instance has a solution when it is well
formed and admits an integral assignment of the declared length satisfying every coded quadratic
inequality. -/
def hasSolution (code : Code) : Prop :=
  wellFormed code ∧
    ∃ assignment : List ℤ,
      assignment.length = code.variableCount ∧
      ∀ constraint ∈ code.constraints, evalConstraint constraint assignment ≤ 0

/-- Expanding `hasSolution` recovers the textbook yes-predicate: a nonempty finite family of
quadratic inequalities in `n ≥ 1` variables together with an integral assignment in `ℤ^n`
satisfying all of them. -/
theorem hasSolution_iff (code : Code) :
    hasSolution code ↔
      0 < code.variableCount ∧
        code.constraints ≠ [] ∧
        (∀ constraint ∈ code.constraints,
          ∀ term ∈ constraint.linearTerms, term.index < code.variableCount) ∧
        (∀ constraint ∈ code.constraints,
          ∀ term ∈ constraint.quadraticTerms,
            term.leftIndex < code.variableCount ∧ term.rightIndex < code.variableCount) ∧
        ∃ assignment : List ℤ,
          assignment.length = code.variableCount ∧
          ∀ constraint ∈ code.constraints, evalConstraint constraint assignment ≤ 0 := by
  rw [hasSolution, wellFormed_iff]
  simp [and_assoc]

/-- The canonical decision problem asking whether a coded finite nonempty system of quadratic
integer inequalities admits an integral solution. -/
noncomputable def decisionProblem : DecisionProblem :=
  DecisionProblem.ofYesSet encodingSize { code | hasSolution code }

/-- The Boolean answer of `decisionProblem` is `true` exactly for the solvable coded systems of
quadratic integer inequalities. -/
theorem decisionProblem_answer_eq_true_iff (code : Code) :
    decisionProblem.answer code = true ↔ hasSolution code := by
  simp [decisionProblem]

namespace LinearTerm

/-- Negating a coded linear monomial keeps its slot and flips only its
coefficient. -/
def negate (term : LinearTerm) : LinearTerm where
  index := term.index
  coefficient := -term.coefficient

end LinearTerm

namespace QuadraticTerm

/-- Negating a coded quadratic monomial preserves its two slots and flips
only its coefficient. -/
def negate (term : QuadraticTerm) : QuadraticTerm where
  leftIndex := term.leftIndex
  rightIndex := term.rightIndex
  coefficient := -term.coefficient

end QuadraticTerm

namespace Constraint

/-- Negating a quadratic inequality flips every coefficient so that the new
constraint evaluates to the opposite integer. -/
def negate (constraint : Constraint) : Constraint where
  constant := -constraint.constant
  linearTerms := constraint.linearTerms.map LinearTerm.negate
  quadraticTerms := constraint.quadraticTerms.map QuadraticTerm.negate

/-- A coded equation is represented by a constraint together with its
opposite inequality. -/
def asEquation (constraint : Constraint) : List Constraint :=
  [constraint, constraint.negate]

end Constraint

/-- Recursive evaluation of the coded linear monomials in a constraint. -/
def evalLinearTerms (assignment : List ℤ) : List LinearTerm → ℤ
  | [] => 0
  | term :: terms =>
      term.coefficient * assignment.getD term.index 0 + evalLinearTerms assignment terms

/-- Recursive evaluation of the coded quadratic monomials in a
constraint. -/
def evalQuadraticTerms (assignment : List ℤ) : List QuadraticTerm → ℤ
  | [] => 0
  | term :: terms =>
      term.coefficient * assignment.getD term.leftIndex 0 * assignment.getD term.rightIndex 0 +
        evalQuadraticTerms assignment terms

/-- The recursive linear-term evaluator agrees with the fold used by
`evalConstraint`. -/
private lemma evalLinearTerms_foldl (terms : List LinearTerm) (assignment : List ℤ) (acc : ℤ) :
    terms.foldl
        (fun current term ↦ current + term.coefficient * assignment.getD term.index 0)
        acc =
      acc + evalLinearTerms assignment terms := by
  induction terms generalizing acc with
  | nil =>
      simp [evalLinearTerms]
  | cons term terms ih =>
      -- Peel off one monomial and regroup the additive accumulator before using the induction
      -- hypothesis on the tail.
      simpa [evalLinearTerms, add_assoc, add_left_comm, add_comm] using
        ih (acc + term.coefficient * assignment.getD term.index 0)

/-- The recursive quadratic-term evaluator agrees with the fold used by
`evalConstraint`. -/
private lemma evalQuadraticTerms_foldl (terms : List QuadraticTerm) (assignment : List ℤ)
    (acc : ℤ) :
    terms.foldl
        (fun current term ↦
          current + term.coefficient * assignment.getD term.leftIndex 0 *
            assignment.getD term.rightIndex 0)
        acc =
      acc + evalQuadraticTerms assignment terms := by
  induction terms generalizing acc with
  | nil =>
      simp [evalQuadraticTerms]
  | cons term terms ih =>
      -- The quadratic contribution of the head monomial can also be separated from the tail
      -- accumulator before applying the inductive normalization.
      simpa [evalQuadraticTerms, add_assoc, add_left_comm, add_comm] using
        ih (acc + term.coefficient * assignment.getD term.leftIndex 0 *
          assignment.getD term.rightIndex 0)

/-- `evalConstraint` splits into the constant term plus the recursive
linear and quadratic contributions. -/
lemma evalConstraint_eq (constraint : Constraint) (assignment : List ℤ) :
    evalConstraint constraint assignment =
      constraint.constant +
        evalLinearTerms assignment constraint.linearTerms +
        evalQuadraticTerms assignment constraint.quadraticTerms := by
  -- Normalize both folds so later correctness proofs can reason about one monomial at a time.
  rw [evalConstraint_def, evalLinearTerms_foldl, evalQuadraticTerms_foldl]
  simp [add_assoc]

/-- Negating all coded linear monomials negates their total contribution. -/
private lemma evalLinearTerms_negate (terms : List LinearTerm) (assignment : List ℤ) :
    evalLinearTerms assignment (terms.map LinearTerm.negate) =
      -evalLinearTerms assignment terms := by
  induction terms with
  | nil =>
      simp [evalLinearTerms]
  | cons term terms ih =>
      -- Negation distributes over the head contribution and the already normalized tail.
      simp [evalLinearTerms, LinearTerm.negate, ih, add_assoc, add_left_comm, add_comm]

/-- Negating all coded quadratic monomials negates their total
contribution. -/
private lemma evalQuadraticTerms_negate (terms : List QuadraticTerm) (assignment : List ℤ) :
    evalQuadraticTerms assignment (terms.map QuadraticTerm.negate) =
      -evalQuadraticTerms assignment terms := by
  induction terms with
  | nil =>
      simp [evalQuadraticTerms]
  | cons term terms ih =>
      -- The quadratic head contribution changes sign exactly once, and so does the normalized
      -- tail contribution.
      simp [evalQuadraticTerms, QuadraticTerm.negate, ih, add_assoc, add_left_comm, add_comm,
        mul_assoc]

/-- Negating a coded inequality negates its evaluation on every
assignment. -/
lemma evalConstraint_negate (constraint : Constraint) (assignment : List ℤ) :
    evalConstraint constraint.negate assignment = -evalConstraint constraint assignment := by
  -- Rewrite both evaluations to explicit term sums and then push negation through each summand.
  rw [Constraint.negate, evalConstraint_eq, evalConstraint_eq, evalLinearTerms_negate,
    evalQuadraticTerms_negate]
  simp [add_assoc, add_left_comm, add_comm]

/-- The paired inequalities of `constraint.asEquation` hold exactly when
the underlying coded polynomial evaluates to zero. -/
lemma equationConstraints_correct (constraint : Constraint) (assignment : List ℤ) :
    (∀ eqConstraint ∈ constraint.asEquation, evalConstraint eqConstraint assignment ≤ 0) ↔
      evalConstraint constraint assignment = 0 := by
  constructor
  · intro hEquation
    -- Read the two inequalities as `evalConstraint constraint assignment ≤ 0` and its opposite.
    have hNonpos :
        evalConstraint constraint assignment ≤ 0 :=
      hEquation constraint (by simp [Constraint.asEquation])
    have hNegNonpos :
        -evalConstraint constraint assignment ≤ 0 := by
      simpa [Constraint.asEquation, evalConstraint_negate] using
        hEquation constraint.negate (by simp [Constraint.asEquation])
    exact le_antisymm hNonpos (neg_nonpos.mp hNegNonpos)
  · intro hZero
    -- Once the compiled polynomial is zero, both inequalities are immediate.
    intro eqConstraint hMem
    rcases List.mem_cons.1 hMem with rfl | hMem
    · simpa [hZero]
    · simp only [List.mem_singleton] at hMem
      subst hMem
      rw [evalConstraint_negate]
      simpa [hZero]

end QuadraticIntegerFeasibility

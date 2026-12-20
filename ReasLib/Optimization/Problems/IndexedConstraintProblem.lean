/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.IndexedFeasibleSet
public import ReasLib.Optimization.Problems.MinimizationProblem

/-!
# Minimization with indexed constraints

A real-valued objective comes with a single family of constraints indexed by a
partition into equalities and nonnegativity inequalities. Forgetting the
constraint presentation leaves a minimization problem on the same feasible set.
The module identifies tight inequalities, their subset with positive multipliers,
and the condition that the objective and constraints are linear.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 8.
-/

@[expose] public section

namespace ReasLib

/-- A minimization problem with one constraint family, partitioned into equality and
nonnegativity indices. Neither a finite decision space nor a nonempty feasible set is required. -/
structure IndexedConstraintProblem (ι X : Type*) (E I : Set ι) where
  objective : X → ℝ
  constraint : ι → X → ℝ
  cover : E ∪ I = Set.univ
  disjoint : Disjoint E I

namespace IndexedConstraintProblem

variable {ι X : Type*} {E I : Set ι}

/-- Present an objective and indexed constraint family with a specified partition. -/
def ofConstraints (f : X → ℝ) (c : ι → X → ℝ) (cover : E ∪ I = Set.univ)
    (disjoint : Disjoint E I) : IndexedConstraintProblem ι X E I :=
  ⟨f, c, cover, disjoint⟩

/-- The indices of the equality constraints in an indexed problem. -/
def equalityIndices (_ : IndexedConstraintProblem ι X E I) : Set ι :=
  E

/-- The indices of the nonnegativity constraints in an indexed problem. -/
def inequalityIndices (_ : IndexedConstraintProblem ι X E I) : Set ι :=
  I

/-- Forget the presentation while retaining the objective and its exact feasible set. -/
def toMinimizationProblem (P : IndexedConstraintProblem ι X E I) : MinimizationProblem X ℝ :=
  ⟨P.objective, Optimization.Constraints.indexedFeasibleSet E I P.constraint⟩

/-- A point is feasible exactly when its equality constraints vanish and its inequality
constraints are nonnegative. -/
theorem mem_feasibleSet_iff (P : IndexedConstraintProblem ι X E I) (x : X) :
    x ∈ P.toMinimizationProblem.feasibleSet ↔
      (∀ i ∈ E, P.constraint i x = 0) ∧ ∀ i ∈ I, 0 ≤ P.constraint i x := Iff.rfl

/-- The tight inequalities of an indexed problem at a decision variable. -/
def activeInequalityIndices (P : IndexedConstraintProblem ι X E I) (x : X) : Set ι :=
  {i | i ∈ I ∧ P.constraint i x = 0}

/-- An index is an active inequality at a point exactly when it is an inequality index and
its constraint value at that point is zero. -/
theorem mem_activeInequalityIndices_iff (P : IndexedConstraintProblem ι X E I) (x : X) (i : ι) :
    i ∈ P.activeInequalityIndices x ↔ i ∈ P.inequalityIndices ∧ P.constraint i x = 0 :=
  Iff.rfl

/-- The tight inequality indices for which the multiplier is positive. -/
def positiveActiveInequalityIndices (P : IndexedConstraintProblem ι X E I)
    (x : X) (multiplier : ι → ℝ) : Set ι :=
  {i | i ∈ P.activeInequalityIndices x ∧ 0 < multiplier i}

/-- An index belongs to the positive-multiplier active set exactly when its inequality is tight
at the point and its multiplier is strictly positive. -/
theorem mem_positiveActiveInequalityIndices_iff (P : IndexedConstraintProblem ι X E I)
    (x : X) (multiplier : ι → ℝ) (i : ι) :
    i ∈ P.positiveActiveInequalityIndices x multiplier ↔
      i ∈ P.activeInequalityIndices x ∧ 0 < multiplier i := Iff.rfl

/-- The tight inequalities with strictly positive multipliers form a subset of all tight
inequalities at the point. -/
theorem positiveActiveInequalityIndices_subset (P : IndexedConstraintProblem ι X E I)
    (x : X) (multiplier : ι → ℝ) :
    P.positiveActiveInequalityIndices x multiplier ⊆ P.activeInequalityIndices x :=
  fun _ hi => hi.1

/-- The objective and each constraint are represented by real linear maps. -/
def HasLinearData [AddCommMonoid X] [Module ℝ X] (P : IndexedConstraintProblem ι X E I) : Prop :=
  (∃ f : X →ₗ[ℝ] ℝ, P.objective = f) ∧ ∀ i, ∃ c : X →ₗ[ℝ] ℝ, P.constraint i = c

end IndexedConstraintProblem
end ReasLib

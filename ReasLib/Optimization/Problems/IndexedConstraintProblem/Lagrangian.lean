/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.IndexedConstraintProblem
public import Mathlib.Order.Filter.Extr
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lagrangians for finite indexed constraints

The Lagrangian subtracts the sum of multiplier-weighted constraints from the
objective. At a feasible point this gives a lower bound on the objective when
inequality multipliers are nonnegative. Minimizing the Lagrangian over a set
therefore gives a lower bound on every feasible objective value in that set.
Multipliers extended by zero give a sum over equalities and tight inequalities.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 8.
-/

@[expose] public section

namespace ReasLib.IndexedConstraintProblem

variable {ι X : Type*} [Fintype ι] {E I : Set ι}

/-- For constraints presented as nonnegative functions, the Lagrangian subtracts
the finite pairing with the multipliers. -/
noncomputable def lagrangian (P : IndexedConstraintProblem ι X E I) (x : X) (lam : ι → ℝ) : ℝ :=
  P.objective x - ∑ i, lam i * P.constraint i x

/-- At a point, the Lagrangian is the objective value minus the sum of each multiplier times
its constraint value over the entire finite index set. -/
theorem lagrangian_apply (P : IndexedConstraintProblem ι X E I) (x : X) (lam : ι → ℝ) :
    P.lagrangian x lam = P.objective x - ∑ i : ι, lam i * P.constraint i x :=
  rfl

/-- On the primal feasible set the Lagrangian is bounded above by the objective.
Only multipliers of inequality constraints must be nonnegative. -/
theorem lagrangian_le_objective (P : IndexedConstraintProblem ι X E I)
    {x : X} {lam : ι → ℝ} (hx : x ∈ P.toMinimizationProblem.feasibleSet)
    (hlam : ∀ i ∈ I, 0 ≤ lam i) : P.lagrangian x lam ≤ P.objective x := by
  apply sub_le_self
  refine Finset.sum_nonneg fun i _ => ?_
  have hi : i ∈ E ∪ I := P.cover ▸ Set.mem_univ i
  rcases hi with he | hi
  · rw [((P.mem_feasibleSet_iff x).mp hx).1 i he, mul_zero]
  · exact mul_nonneg (hlam i hi) (((P.mem_feasibleSet_iff x).mp hx).2 i hi)

/-- Attained weak duality for a finite indexed problem. The Lagrangian at a minimizer
on S bounds the objective at every primal feasible point of S. -/
theorem weakDuality (P : IndexedConstraintProblem ι X E I) {S : Set X} {x x' : X}
    {lam : ι → ℝ} (hx' : x' ∈ P.toMinimizationProblem.feasibleSet) (hxS : x' ∈ S)
    (hmin : IsMinOn (fun z => P.lagrangian z lam) S x) (hlam : ∀ i ∈ I, 0 ≤ lam i) :
    P.lagrangian x lam ≤ P.objective x' :=
  ((isMinOn_iff.mp hmin) x' hxS).trans (P.lagrangian_le_objective hx' hlam)

/-- Extending multipliers by zero outside the active constraints splits the full weighted
sum into the sums over the equality indices and the tight inequality indices. -/
theorem sum_active_multiplier_smul
    (problem : IndexedConstraintProblem ι X E I) (xStar : X) (lam : ι → ℝ)
    {V : Type*} [AddCommMonoid V] [Module ℝ V] (v : ι → V)
    [decActive : DecidablePred (fun i : ι ↦ i ∈ Optimization.Constraints.activeConstraintIndices
      E I problem.constraint xStar)]
    [decEq : DecidablePred (fun i : ι ↦ i ∈ E)]
    [decTight : DecidablePred (fun i : ι ↦ i ∈ problem.activeInequalityIndices xStar)] :
    ∑ i : ι, (if i ∈ Optimization.Constraints.activeConstraintIndices E I problem.constraint xStar
      then lam i else 0) • v i =
      (∑ i : ι, if i ∈ E then lam i • v i else 0) +
        ∑ i : ι, if i ∈ problem.activeInequalityIndices xStar then lam i • v i else 0 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hmem : i ∈ Optimization.Constraints.activeConstraintIndices E I problem.constraint xStar ↔
      i ∈ E ∨ i ∈ problem.activeInequalityIndices xStar := Iff.rfl
  by_cases he : i ∈ E
  · have ha : i ∉ problem.activeInequalityIndices xStar :=
      fun ha ↦ Set.disjoint_left.mp problem.disjoint he ha.1
    simp [he, ha, hmem.mpr (Or.inl he)]
  · by_cases ha : i ∈ problem.activeInequalityIndices xStar
    · simp [he, ha, hmem.mpr (Or.inr ha)]
    · have hn : i ∉ Optimization.Constraints.activeConstraintIndices
          E I problem.constraint xStar := fun hi ↦ (hmem.mp hi).elim he ha
      simp [he, ha, hn]

end ReasLib.IndexedConstraintProblem

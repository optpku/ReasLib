/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.PolarSet
public import ReasLib.Optimization.LinearProgramming.QuerySolver

/-!
# Separation on a polar set by linear optimization

A rational query point belongs to the polar of a set if its linear objective
is at most one throughout the set. An optimization solver can certify this
by returning a maximum at most one. If the maximum exceeds one, an optimizer
provides the normal of a valid polar inequality that the query point violates.

This construction turns a polynomial-time optimization solver into a
polynomial-time separation solver for the polar.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 7.5.
-/

@[expose] public section

open scoped Matrix Set

namespace RationalLinearQuery

variable {n : ℕ}

/-- Membership of the rational query point `π` in the polar `P*` is equivalent to the inequality
`π · x ≤ 1` for all `x ∈ P`. -/
theorem point_mem_polar_iff
    (P : Set (EuclideanSpace ℝ (Fin n))) (π : Fin n → ℚ) :
    point π ∈ Pᵒ⊙ ↔
      ∀ x ∈ P, objective π x ≤ 1 := by
  simpa [objective, point] using
    Set.mem_polarSet_iff_dotProduct P (point π)

/-- From an optimization solver on `P`, one obtains a polynomial-time separation solver for the
polar `P*`. -/
noncomputable def OptimizationSolver.separationOnPolar
    {P : Set (EuclideanSpace ℝ (Fin n))}
    (solver : OptimizationSolver P) :
    SeparationSolver (Pᵒ⊙) where
  solve π :=
    let solution : OptimizationSolution P π := solver.solve π
    if hinside : solution.objectiveValue ≤ 1 then
      SeparationResult.inside <| by
        rw [point_mem_polar_iff]
        intro x hx
        change objective π solution.point ≤ 1 at hinside
        exact le_trans (solution.is_optimal hx) hinside
    else
      SeparationResult.cut solution.point
        (by
          intro y hy
          have hy' := (Set.mem_polarSet_iff_dotProduct P y).1 hy solution.point
            solution.point_mem
          simpa [dotProduct_comm] using hy')
        (by
          change ¬ (objective π solution.point ≤ 1) at hinside
          have hseparates : 1 < objective π solution.point :=
            lt_of_not_ge hinside
          simpa [objective, dotProduct_comm] using hseparates)
  runtime := solver.runtime
  time_bound := solver.time_bound
  runtime_le := solver.runtime_le

/-- From an optimization solver on `P`, one obtains polynomial-time separability of the
polar `P*`. -/
theorem OptimizationSolver.nonempty_separationOnPolar
    {P : Set (EuclideanSpace ℝ (Fin n))}
    (solver : OptimizationSolver P) :
    Nonempty (SeparationSolver (Pᵒ⊙)) := by
  exact ⟨OptimizationSolver.separationOnPolar solver⟩

/-- If optimization on `P` admits a polynomial-time solver, then separation on its polar
`Pᵒ⊙` also admits a polynomial-time solver. -/
theorem nonempty_separationSolver_polar_of_nonempty_optimizationSolver
    {P : Set (EuclideanSpace ℝ (Fin n))} :
    Nonempty (OptimizationSolver P) →
      Nonempty (SeparationSolver (Pᵒ⊙)) := by
  intro hopt
  rcases hopt with ⟨solver⟩
  exact solver.nonempty_separationOnPolar

end RationalLinearQuery

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.MixedConstraint
public import Mathlib.Order.Filter.Extr
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Minimizing a concave quadratic on a triangle

The triangle is defined by `x₀ ≤ 8`, `x₁ ≤ 8`, and `x₀ + x₁ ≥ 1`.
The point `(2, 2)` satisfies all three inequalities strictly and supplies
a starting point for an inverse penalty method. Coordinate bounds and
a factorization of the objective gap show that the negative sum of
squared coordinates has the unique minimizer `(8, 8)`.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 10.
-/

@[expose] public section

noncomputable section

namespace ReasLib.Optimization.TriangleQuadratic

open ReasLib.Optimization.Constraints (MixedConstraintProblem)

/-- The negative sum of the squares of the two coordinates. -/
def objective (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(x 0) ^ (2 : ℕ) - (x 1) ^ (2 : ℕ)

/-- The three affine inequality constraints are `8 - x 0`, `8 - x 1`, and
`x 0 + x 1 - 1`, in that order. -/
def constraint (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  match i.1 with
  | 0 => 8 - x 0
  | 1 => 8 - x 1
  | _ => x 0 + x 1 - 1

/-- The negative quadratic problem with no equalities and three nonnegative affine constraints:
`8 - x 0`, `8 - x 1`, and `x 0 + x 1 - 1`. -/
def problem : MixedConstraintProblem 2 3 where
  eqCount := 0
  eqCount_le := Nat.zero_le 3
  objective := objective
  constraint := constraint

/-- The strict feasible set for the inverse penalty method, given by
`x 0 < 8`, `x 1 < 8`, and `1 < x 0 + x 1`. -/
def strictFeasibleSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 < 8 ∧ x 1 < 8 ∧ 1 < x 0 + x 1}

/-- A point is feasible exactly when `x 0 ≤ 8`, `x 1 ≤ 8`, and `1 ≤ x 0 + x 1`. -/
theorem mem_feasibleSet_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ problem.feasibleSet ↔ x 0 ≤ 8 ∧ x 1 ≤ 8 ∧ 1 ≤ x 0 + x 1 := by
  rw [MixedConstraintProblem.mem_feasibleSet_iff]
  simp [problem, constraint, Fin.forall_fin_succ, sub_nonneg]

/-- A point is strictly feasible exactly when `x 0 < 8`, `x 1 < 8`, and `1 < x 0 + x 1`. -/
theorem mem_strictFeasibleSet_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ strictFeasibleSet ↔ x 0 < 8 ∧ x 1 < 8 ∧ 1 < x 0 + x 1 :=
  Iff.rfl

/-- The designated initial point `(2, 2)ᵀ`. -/
def initialPoint : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (2 : ℝ) + EuclideanSpace.single 1 (2 : ℝ)

/-- The constrained optimizer `(8, 8)ᵀ`. -/
def solution : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (8 : ℝ) + EuclideanSpace.single 1 (8 : ℝ)

/-- The initial point `(2, 2)ᵀ` satisfies all three inequalities strictly. -/
theorem initialPoint_mem_strictFeasibleSet :
    initialPoint ∈ strictFeasibleSet := by
  rw [mem_strictFeasibleSet_iff]
  norm_num [initialPoint]

/-- Every strictly feasible point belongs to the weak feasible set. -/
theorem strictFeasibleSet_subset_feasibleSet :
    strictFeasibleSet ⊆ problem.feasibleSet := by
  intro x hx
  rcases (mem_strictFeasibleSet_iff x).1 hx with ⟨hx0, hx1, hsum⟩
  exact (mem_feasibleSet_iff x).2
    ⟨le_of_lt hx0, le_of_lt hx1, le_of_lt hsum⟩

/-- The initial point `(2, 2)ᵀ` belongs to the weak feasible set. -/
theorem initialPoint_mem_feasibleSet :
    initialPoint ∈ problem.feasibleSet :=
  strictFeasibleSet_subset_feasibleSet
    initialPoint_mem_strictFeasibleSet

/-- Both coordinates of a feasible point lie in the interval `[-7, 8]`. -/
private theorem coord_bounds_of_mem_feasibleSet
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ problem.feasibleSet) :
    -7 ≤ x 0 ∧ x 0 ≤ 8 ∧ -7 ≤ x 1 ∧ x 1 ≤ 8 := by
  -- Unpack the feasibility inequalities and recover the lower bounds from the sum constraint.
  rcases (mem_feasibleSet_iff x).1 hx with ⟨hx0_le, hx1_le, hsum⟩
  have hx0_ge : -7 ≤ x 0 := by
    linarith
  have hx1_ge : -7 ≤ x 1 := by
    linarith
  exact ⟨hx0_ge, hx0_le, hx1_ge, hx1_le⟩

/-- The objective gap relative to `(8, 8)ᵀ` factors into a sum of two coordinate gaps. -/
private theorem objective_sub_solution (x : EuclideanSpace ℝ (Fin 2)) :
    problem.objective x -
        problem.objective solution =
      (8 - x 0) * (8 + x 0) + (8 - x 1) * (8 + x 1) := by
  -- Expand the objective at the candidate point `(8, 8)` and collect the quadratic gaps.
  norm_num
    [problem, objective, solution]
  ring

/-- The objective at `(8, 8)ᵀ` is at most the objective at any feasible point. -/
private theorem solution_objective_le_of_mem_feasibleSet
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ problem.feasibleSet) :
    problem.objective solution ≤
      problem.objective x := by
  -- The factored gap is a sum of two nonnegative boundary terms on the feasible set.
  rcases coord_bounds_of_mem_feasibleSet hx with
    ⟨hx0_ge, hx0_le, hx1_ge, hx1_le⟩
  have hterm0_nonneg : 0 ≤ (8 - x 0) * (8 + x 0) := by
    have hleft : 0 ≤ 8 - x 0 := sub_nonneg.mpr hx0_le
    have hright : 0 ≤ 8 + x 0 := by
      linarith
    exact mul_nonneg hleft hright
  have hterm1_nonneg : 0 ≤ (8 - x 1) * (8 + x 1) := by
    have hleft : 0 ≤ 8 - x 1 := sub_nonneg.mpr hx1_le
    have hright : 0 ≤ 8 + x 1 := by
      linarith
    exact mul_nonneg hleft hright
  have hdiff_nonneg :
      0 ≤ problem.objective x -
        problem.objective solution := by
    rw [objective_sub_solution]
    exact add_nonneg hterm0_nonneg hterm1_nonneg
  linarith

/-- If both coordinates are at most `a` and their sum is at least a positive number `b`,
their sum of squares is strictly below that of `(a, a)` whenever either coordinate differs
from `a`. -/
theorem sq_add_sq_lt_of_ne_corner {a b u v : ℝ} (hb : 0 < b)
    (hu : u ≤ a) (hv : v ≤ a) (hsum : b ≤ u + v) (hne : u ≠ a ∨ v ≠ a) :
    u ^ 2 + v ^ 2 < a ^ 2 + a ^ 2 := by
  have hu_lower : -a < u := by linarith
  have hv_lower : -a < v := by linarith
  rcases hne with hne | hne
  · exact add_lt_add_of_lt_of_le (sq_lt_sq' hu_lower (lt_of_le_of_ne hu hne))
      (sq_le_sq' hv_lower.le hv)
  · exact add_lt_add_of_le_of_lt (sq_le_sq' hu_lower.le hu)
      (sq_lt_sq' hv_lower (lt_of_le_of_ne hv hne))

/-- A feasible point with the same objective value as `(8, 8)ᵀ` equals that point. -/
private theorem eq_solution_of_mem_feasibleSet_of_objective_eq
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ problem.feasibleSet)
    (hobj :
      problem.objective x =
        problem.objective solution) :
    x = solution := by
  by_cases hne : x 0 ≠ 8 ∨ x 1 ≠ 8
  · rcases (mem_feasibleSet_iff x).1 hx with ⟨hx0, hx1, hsum⟩
    have hsq := sq_add_sq_lt_of_ne_corner (b := 1) (by norm_num) hx0 hx1 hsum hne
    change -(x 0) ^ (2 : ℕ) - (x 1) ^ (2 : ℕ) =
      -(solution 0) ^ (2 : ℕ) - (solution 1) ^ (2 : ℕ) at hobj
    norm_num [solution] at hobj
    exfalso
    linarith
  · obtain ⟨hx0, hx1⟩ := not_or.mp hne
    ext i
    fin_cases i
    · simpa [solution] using (not_not.mp hx0)
    · simpa [solution] using (not_not.mp hx1)

/-- The point `(8, 8)ᵀ` minimizes the negative quadratic objective on the weak feasible set. -/
theorem solution_isMinOn_feasibleSet :
    IsMinOn
      problem.objective
      problem.feasibleSet
      solution := by
  rw [isMinOn_iff]
  intro x hx
  -- The feasible-set geometry already packages the comparison with every competitor.
  exact solution_objective_le_of_mem_feasibleSet hx

/-- The point `(8, 8)ᵀ` satisfies all three weak inequalities. -/
theorem solution_mem_feasibleSet :
    solution ∈ problem.feasibleSet := by
  rw [mem_feasibleSet_iff]
  norm_num [solution]

/-- Every feasible minimizer of the negative quadratic objective equals `(8, 8)ᵀ`. -/
theorem eq_solution_of_isMinOn_feasibleSet
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ problem.feasibleSet)
    (hmin : IsMinOn
      problem.objective
      problem.feasibleSet
      x) :
    x = solution := by
  -- Compare the two minimizers against each other to force objective equality.
  have hx_le :
      problem.objective x ≤
        problem.objective solution :=
    (isMinOn_iff.mp hmin) _ solution_mem_feasibleSet
  have hsolution_le :
      problem.objective solution ≤
        problem.objective x :=
    (isMinOn_iff.mp solution_isMinOn_feasibleSet) _ hx
  have hobj :
      problem.objective x =
        problem.objective solution :=
    le_antisymm hx_le hsolution_le
  -- The equal-objective case pins both coordinates at their bounds.
  exact eq_solution_of_mem_feasibleSet_of_objective_eq hx hobj

end ReasLib.Optimization.TriangleQuadratic

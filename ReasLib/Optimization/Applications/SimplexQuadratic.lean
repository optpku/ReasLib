/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.QuadraticProgram
public import Mathlib.Order.Filter.Extr
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A quadratic program on a planar simplex

The objective is `(x - y - 1)² + (y - 4)² - 17`, and the four
linear inequalities include nonnegativity and `x + y ≤ 2`.
The feasible point `(4 / 5, 6 / 5)` attains the minimum value
`-36 / 5`. The proof writes the objective gap as two squares plus a
nonnegative multiple of the slack in `x + y ≤ 2`.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 9.
-/

@[expose] public section

noncomputable section

namespace ReasLib.Optimization.SimplexQuadratic

open Matrix

/-- The linear coefficient vector `(-2, -6)ᵀ` of the quadratic objective. -/
def linearTerm : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(-2 : ℝ), -6]

/-- The Hessian `[[2, -2], [-2, 4]]` of the quadratic objective. -/
def hessian : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(2 : ℝ), -2; -2, 4]

/-- The matrix whose four rows encode `(x 0 + x 1) / 2 ≤ 1`, `-x 0 + x 1 ≤ 2`,
`0 ≤ x 0`, and `0 ≤ x 1` in that order when paired with the inequality bound. -/
def constraintMatrix : Matrix (Fin 4) (Fin 2) ℝ :=
  !![(-1 : ℝ), -1; 1, -1; 1, 0; 0, 1]

/-- The lower bound vector `(-2, -2, 0, 0)ᵀ` for the four linear inequality rows. -/
def constraintBound : EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm ![(-2 : ℝ), -2, 0, 0]

/-- The constrained optimizer with coordinates `(4 / 5, 6 / 5)`. -/
def optimizer : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(4 / 5 : ℝ), 6 / 5]

/-- The planar quadratic program with the specified Hessian and linear term, no equality
constraints, and four linear inequality constraints. -/
def problem : QuadraticProgram 2 0 4 where
  G := hessian
  hG_symm := by
    change hessian.transpose = hessian
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hessian]
  g := linearTerm
  Aeq := 0
  beq := 0
  Aineq := constraintMatrix
  bineq := constraintBound

/-- The quadratic objective evaluates to
`x 0 ^ 2 + 2 * x 1 ^ 2 - 2 * x 0 - 6 * x 1 - 2 * x 0 * x 1`. -/
@[simp] theorem objective_apply (x : EuclideanSpace ℝ (Fin 2)) :
    problem.objective x =
      x 0 ^ (2 : ℕ) + 2 * x 1 ^ (2 : ℕ) - 2 * x 0 - 6 * x 1 - 2 * x 0 * x 1 := by
  rw [QuadraticProgram.objective_eq]
  change (1 / 2 : ℝ) * dotProduct x.ofLp (hessian.mulVec x.ofLp) +
    dotProduct ![(-2 : ℝ), -6] x.ofLp = _
  simp [hessian, vecHead, vecTail]
  ring

/-- A point is feasible exactly when
`(1 / 2) * x 0 + (1 / 2) * x 1 ≤ 1`, `-x 0 + x 1 ≤ 2`, `0 ≤ x 0`, and `0 ≤ x 1`. -/
@[simp] theorem mem_feasibleSet_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ problem.feasibleSet ↔
      (1 / 2 : ℝ) * x 0 + (1 / 2 : ℝ) * x 1 ≤ 1 ∧
        -x 0 + x 1 ≤ 2 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  rw [QuadraticProgram.mem_feasibleSet_iff]
  have heq : problem.Aeq.mulVec x = problem.beq := by
    funext i
    exact Fin.elim0 i
  rw [and_iff_right heq]
  change (∀ i : Fin 4, ![(-2 : ℝ), -2, 0, 0] i ≤ (constraintMatrix.mulVec x.ofLp) i) ↔ _
  simp [Fin.forall_fin_succ, constraintMatrix, Matrix.mulVec_apply, Matrix.row,
    Matrix.vec2_dotProduct]
  constructor
  · rintro ⟨h₀, h₁, h₂, h₃⟩
    exact ⟨by linarith, by linarith, h₂, h₃⟩
  · rintro ⟨h₀, h₁, h₂, h₃⟩
    exact ⟨by linarith, by linarith, h₂, h₃⟩

/-- Completing the square gives the objective as `(x 0 - x 1 - 1)^2 + (x 1 - 4)^2 - 17`. -/
theorem objective_eq_completedSquare (x : EuclideanSpace ℝ (Fin 2)) :
    problem.objective x =
      (x 0 - x 1 - 1) ^ (2 : ℕ) + (x 1 - 4) ^ (2 : ℕ) - 17 := by
  rw [objective_apply]
  ring

/-- The point `(4 / 5, 6 / 5)` satisfies all four inequality constraints. -/
theorem optimizer_mem_feasibleSet : optimizer ∈ problem.feasibleSet := by
  rw [mem_feasibleSet_iff]
  change (1 / 2 : ℝ) * (4 / 5) + (1 / 2) * (6 / 5) ≤ 1 ∧
    -(4 / 5 : ℝ) + 6 / 5 ≤ 2 ∧ 0 ≤ (4 / 5 : ℝ) ∧ 0 ≤ (6 / 5 : ℝ)
  norm_num

/-- The objective value at `(4 / 5, 6 / 5)` is `-36 / 5`. -/
theorem optimalValue : problem.objective optimizer = -(36 / 5 : ℝ) := by
  rw [objective_apply]
  change (4 / 5 : ℝ) ^ (2 : ℕ) + 2 * (6 / 5) ^ (2 : ℕ) -
    2 * (4 / 5) - 6 * (6 / 5) - 2 * (4 / 5) * (6 / 5) = -(36 / 5 : ℝ)
  norm_num

/-- The point `(4 / 5, 6 / 5)` minimizes the quadratic objective over the four-inequality
feasible set. -/
theorem optimizer_isMinOn : IsMinOn problem.objective problem.feasibleSet optimizer := by
  rw [isMinOn_iff]
  intro x hx
  have hx₀ := (mem_feasibleSet_iff x).mp hx |>.1
  have hSlack : (0 : ℝ) ≤ 2 - x 0 - x 1 := by linarith
  have hGap :
      problem.objective x + (36 / 5 : ℝ) =
        (x 1 - 6 / 5) ^ (2 : ℕ) + (x 0 - x 1 + 2 / 5) ^ (2 : ℕ) +
          (14 / 5 : ℝ) * (2 - x 0 - x 1) := by
    rw [objective_apply]
    ring
  rw [optimalValue]
  linarith [sq_nonneg (x 1 - 6 / 5), sq_nonneg (x 0 - x 1 + 2 / 5)]

end ReasLib.Optimization.SimplexQuadratic

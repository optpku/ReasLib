/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Optimization.Problems.QuadraticProgram
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A diagonal quadratic program in the nonnegative orthant

This two-variable program minimizes a diagonal quadratic subject to
nonnegative coordinates and two additional affine lower bounds.
Completing the square writes the objective as the squared distance to
`(500, 500)` minus `500000`. The center satisfies all four inequalities
and attains the minimum.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 9.
-/

@[expose] public section

noncomputable section

/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

namespace ReasLib.Optimization.OrthantQuadratic

open Matrix

/-- The linear coefficient vector `(-1000, -1000)ᵀ` of the quadratic objective. -/
def linearTerm : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(-1000 : ℝ), -1000]

/-- The constant Hessian matrix `[[2, 0], [0, 2]]` of the quadratic objective. -/
def hessian : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun _ ↦ (2 : ℝ)

/-- The inequality matrix encoding
`3 ≤ 3 * x 0 + x 1`, `4 ≤ x 0 + 4 * x 1`, `0 ≤ x 0`, and `0 ≤ x 1`. -/
def constraintMatrix : Matrix (Fin 4) (Fin 2) ℝ :=
  !![(3 : ℝ), 1; 1, 4; 1, 0; 0, 1]

/-- The right-hand side vector `(3, 4, 0, 0)ᵀ` of the four lower-bound inequalities. -/
def constraintBound : EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm ![(3 : ℝ), 4, 0, 0]

/-- The point `(500, 500)ᵀ` minimizing the quadratic objective on the feasible set. -/
def optimizer : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(500 : ℝ), (500 : ℝ)]

/-- The two-variable diagonal quadratic program with four lower-bound inequalities, including
nonnegativity of both coordinates, and no equality constraints. -/
def problem : QuadraticProgram 2 0 4 where
  G := hessian
  hG_symm := Matrix.isSymm_diagonal (fun _ : Fin 2 ↦ (2 : ℝ))
  g := linearTerm
  Aeq := 0
  beq := 0
  Aineq := constraintMatrix
  bineq := constraintBound

/-- At every point, the objective is the sum of the two squared coordinates minus
`1000` times each coordinate. -/
@[simp] theorem objective_apply (x : EuclideanSpace ℝ (Fin 2)) :
    problem.objective x =
      x 0 ^ (2 : ℕ) + x 1 ^ (2 : ℕ) - 1000 * x 0 - 1000 * x 1 := by
  rw [QuadraticProgram.objective_eq]
  change (1 / 2 : ℝ) * dotProduct x (hessian.mulVec x) +
    dotProduct ![(-1000 : ℝ), -1000] x = _
  simp [hessian, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]
  ring

/-- A point is feasible exactly when it satisfies the two affine lower bounds and both
coordinates are nonnegative. -/
@[simp] theorem mem_feasibleSet_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ problem.feasibleSet ↔
      3 ≤ 3 * x 0 + x 1 ∧
        4 ≤ x 0 + 4 * x 1 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  rw [QuadraticProgram.mem_feasibleSet_iff]
  change (_ ∧ ∀ i : Fin 4, ![(3 : ℝ), 4, 0, 0] i ≤ (constraintMatrix.mulVec x) i) ↔ _
  constructor
  · rintro ⟨_, hIneq⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [constraintMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hIneq 0
    · simpa [constraintMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hIneq 1
    · simpa [constraintMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hIneq 2
    · simpa [constraintMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hIneq 3
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨funext fun i ↦ Fin.elim0 i, ?_⟩
    intro i
    fin_cases i
    · simpa [constraintMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    · simpa [constraintMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
    · simpa [constraintMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h2
    · simpa [constraintMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h3

/-- Completing the square expresses the objective as the sum of the squared coordinate
displacements from `(500, 500)ᵀ`, minus `500000`. -/
theorem objective_eq_completedSquare (x : EuclideanSpace ℝ (Fin 2)) :
    problem.objective x =
      (x 0 - 500) ^ (2 : ℕ) + (x 1 - 500) ^ (2 : ℕ) - 500000 := by
  rw [objective_apply]
  ring

/-- The point `(500, 500)ᵀ` satisfies all four inequalities defining the feasible set. -/
theorem optimizer_mem_feasibleSet : optimizer ∈ problem.feasibleSet := by
  rw [mem_feasibleSet_iff]
  norm_num [optimizer, EuclideanSpace.equiv]

/-- The feasible point `(500, 500)ᵀ` minimizes the quadratic objective on the region given by
`3 ≤ 3 * x 0 + x 1`, `4 ≤ x 0 + 4 * x 1`, `0 ≤ x 0`, and `0 ≤ x 1`. -/
theorem isMinOn : IsMinOn problem.objective problem.feasibleSet optimizer := by
  rw [isMinOn_iff]
  intro x hx
  have hOptimizer : problem.objective optimizer = -500000 := by
    rw [objective_eq_completedSquare]
    norm_num [optimizer, EuclideanSpace.equiv]
  rw [hOptimizer, objective_eq_completedSquare]
  nlinarith [sq_nonneg (x 0 - 500), sq_nonneg (x 1 - 500)]

/-- The quadratic objective attains its optimal value `-500000` at `(500, 500)ᵀ`. -/
theorem optimalValue : problem.objective optimizer = -500000 := by
  rw [objective_eq_completedSquare]
  norm_num [optimizer, EuclideanSpace.equiv]

end ReasLib.Optimization.OrthantQuadratic

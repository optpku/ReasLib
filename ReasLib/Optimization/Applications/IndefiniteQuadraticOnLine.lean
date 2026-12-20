/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.QuadraticProgram
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An indefinite quadratic on a line

The quadratic `x₀² - x₁² - x₂²` has an indefinite Hessian on the ambient
space. Two independent affine constraints reduce the feasible set to the
line `(-2t, t + 1, t)`. On that line the objective is
`2t² - 2t - 1`, with minimum at `t = 1 / 2`. The module verifies
global minimality on the line and the equality-constrained stationarity
equations with multipliers `(-2, -1)`.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 9.
-/

@[expose] public section

noncomputable section

open Matrix

namespace ReasLib.Optimization.IndefiniteQuadraticOnLine

/-- The Hessian `diag(2, -2, -2)` of the quadratic form `x 0^2 - x 1^2 - x 2^2`. -/
def hessian : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(2 : ℝ), 0, 0; 0, -2, 0; 0, 0, -2]

/-- The constraint columns `(1, 1, 1)ᵀ` and `(0, 1, -1)ᵀ` in the stationarity
equation `A λ = G x`. -/
def constraintMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  !![(1 : ℝ), 0; 1, 1; 1, -1]

private theorem hessian_mulVec (x : EuclideanSpace ℝ (Fin 3)) :
    hessian.mulVec x = ![2 * x 0, -2 * x 1, -2 * x 2] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hessian]

private theorem constraintTranspose_mulVec (x : EuclideanSpace ℝ (Fin 3)) :
    constraintMatrixᵀ.mulVec x = ![x 0 + x 1 + x 2, x 1 - x 2] := by
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, constraintMatrix]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, constraintMatrix]
    ring

private theorem hessian_isSymm : hessian.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hessian]

private theorem constraintMatrix_rank : Matrix.rank constraintMatrix = 2 := by
  -- The last two rows form an invertible minor.
  have hminor : constraintMatrix.submatrix Fin.succ (fun j : Fin 2 => j) =
      (!![(1 : ℝ), 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [constraintMatrix, Fin.succ]
  have hunit : IsUnit (!![(1 : ℝ), 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    norm_num [Matrix.det_fin_two]
  have hminorRank : Matrix.rank (constraintMatrix.submatrix Fin.succ (fun j : Fin 2 => j)) =
      2 := by
    rw [hminor]
    simpa only [Fintype.card_fin] using Matrix.rank_of_isUnit _ hunit
  have hge : 2 ≤ Matrix.rank constraintMatrix := by
    calc
      2 = Matrix.rank (constraintMatrix.submatrix Fin.succ (fun j : Fin 2 => j)) :=
        hminorRank.symm
      _ ≤ Matrix.rank constraintMatrix :=
        Matrix.rank_submatrix_le constraintMatrix Fin.succ (fun j : Fin 2 => j)
  exact le_antisymm (Matrix.rank_le_width constraintMatrix) hge

/-- The equality-constrained quadratic program with objective `x 0^2 - x 1^2 - x 2^2`
and constraints `x 0 + x 1 + x 2 = 1` and `x 1 - x 2 = 1`. -/
def problem : QuadraticProgram 3 2 0 where
  g := 0
  G := hessian
  Aeq := constraintMatrixᵀ
  beq := !₂[(1 : ℝ), 1]
  Aineq := 0
  bineq := 0
  hG_symm := by as_aux_lemma => exact hessian_isSymm

/-- The two constraint columns of the quadratic program are linearly independent. -/
theorem problem_hasFullEqualityColumnRank : problem.HasFullEqualityColumnRank := by
  simpa only [QuadraticProgram.HasFullEqualityColumnRank, QuadraticProgram.equalityConstraintMatrix,
    problem, Matrix.transpose_transpose] using constraintMatrix_rank

/-- The quadratic program evaluates at `x` to `x 0^2 - x 1^2 - x 2^2`. -/
theorem objective_apply (x : EuclideanSpace ℝ (Fin 3)) :
    problem.objective x = x 0 ^ (2 : ℕ) - x 1 ^ (2 : ℕ) - x 2 ^ (2 : ℕ) := by
  simp [QuadraticProgram.objective, problem, hessian_mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Feasibility is equivalent to the two scalar equalities
`x 0 + x 1 + x 2 = 1` and `x 1 - x 2 = 1`. -/
theorem mem_feasibleSet_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ problem.feasibleSet ↔ x 0 + x 1 + x 2 = 1 ∧ x 1 - x 2 = 1 := by
  rw [QuadraticProgram.mem_feasibleSet_iff]
  change (constraintMatrixᵀ.mulVec x = ![(1 : ℝ), 1] ∧
    ∀ i : Fin 0, problem.bineq i ≤ (problem.Aineq.mulVec x) i) ↔ _
  rw [constraintTranspose_mulVec]
  constructor
  · rintro ⟨heq, _⟩
    exact ⟨congrFun heq 0, congrFun heq 1⟩
  · rintro ⟨hsum, hdiff⟩
    refine ⟨?_, fun i ↦ Fin.elim0 i⟩
    ext i
    fin_cases i
    · exact hsum
    · exact hdiff

/-- Eliminating `x 0` and `x 1` from the constraints gives
the parametrization `(-2 * t, t + 1, t)`. -/
def parametrization (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-2 * t, t + 1, t]

/-- The solution point `(-1, 3 / 2, 1 / 2)ᵀ` on the feasible line. -/
def solution : EuclideanSpace ℝ (Fin 3) :=
  !₂[(-1 : ℝ), 3 / 2, 1 / 2]

/-- The multiplier vector `(-2, -1)ᵀ` for the stationarity convention `A λ = G x`. -/
def multipliers : EuclideanSpace ℝ (Fin 2) :=
  !₂[(-2 : ℝ), -1]

/-- The solution satisfies both equality constraints. -/
theorem solution_mem_feasibleSet : solution ∈ problem.feasibleSet := by
  rw [mem_feasibleSet_iff]
  norm_num [solution, Matrix.cons_val_two]

/-- The Hessian applied to the solution equals `(-2, -3, -1)ᵀ`, the objective gradient
at that point. -/
theorem gradientAtSolution_eq :
    problem.G.mulVec solution = ![(-2 : ℝ), -3, -1] := by
  change hessian.mulVec solution = _
  rw [hessian_mulVec]
  ext i
  fin_cases i <;> norm_num [solution, Matrix.cons_val_two]

/-- Each feasible point is obtained from its third coordinate by substituting
`x 1 = x 2 + 1` and `x 0 = -2 * x 2`. -/
theorem eq_parametrization_of_mem_feasibleSet
    (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ problem.feasibleSet) :
    x = parametrization (x 2) := by
  rcases (mem_feasibleSet_iff x).1 hx with ⟨hsum, hdiff⟩
  have hx1 : x 1 = x 2 + 1 := by
    linarith
  have hx0 : x 0 = -2 * x 2 := by
    linarith
  ext i
  fin_cases i
  · simpa [parametrization] using hx0
  · simpa [parametrization] using hx1
  · simp [parametrization]

/-- Along the feasible line `(-2 * t, t + 1, t)`, the objective is
`4 * t^2 - (t + 1)^2 - t^2`. -/
theorem objective_eq_reduced (t : ℝ) :
    problem.objective (parametrization t) =
      4 * t ^ (2 : ℕ) - (t + 1) ^ (2 : ℕ) - t ^ (2 : ℕ) := by
  rw [objective_apply]
  simp [parametrization]
  ring

/-- The point `(-1, 3 / 2, 1 / 2)ᵀ` globally minimizes the quadratic objective on the
line given by `x 0 + x 1 + x 2 = 1` and `x 1 - x 2 = 1`. -/
theorem isMinOn : IsMinOn problem.objective problem.feasibleSet solution := by
  rw [isMinOn_iff]
  intro x hx
  have hparam : x = parametrization (x 2) :=
    eq_parametrization_of_mem_feasibleSet x hx
  have hsolution : solution = parametrization (1 / 2) := by
    ext i
    fin_cases i <;> norm_num [solution, parametrization]
  rw [hsolution, hparam, objective_eq_reduced, objective_eq_reduced]
  nlinarith [sq_nonneg (x 2 - 1 / 2)]

/-- The multiplier vector `(-2, -1)ᵀ` satisfies `A λ = G x` at the solution,
with both sides equal to `(-2, -3, -1)ᵀ`. -/
theorem stationarity :
    problem.equalityConstraintMatrix.mulVec multipliers = problem.G.mulVec solution := by
  calc
    problem.equalityConstraintMatrix.mulVec multipliers = ![(-2 : ℝ), -3, -1] := by
      rw [show problem.equalityConstraintMatrix = constraintMatrix by
        simp [QuadraticProgram.equalityConstraintMatrix, problem]]
      ext i
      fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, constraintMatrix,
        multipliers]
    _ = problem.G.mulVec solution := gradientAtSolution_eq.symm

end ReasLib.Optimization.IndefiniteQuadraticOnLine

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.MixedPenalty.Power
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quadratic penalties on a parabola

This module minimizes the two linear objectives `-2x + y` and `x + y`
subject to `y = x²`. Completing the square gives the constrained
minimizers `(1, 1)` and `(-1 / 2, 1 / 4)`, respectively. Adding
`σ (y - x²)²` with `σ > 0` gives unconstrained minimizers obtained
by shifting these points downward by `1 / (2σ)`. The module also
proves convergence of the first penalty path as `σ` tends to infinity.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 10.
-/

@[expose] public section

open Filter
open ReasLib.Optimization.Constraints

noncomputable section

namespace ReasLib.Optimization.ParabolicPenalty

/-- The linear objective `x ↦ -2 * x 0 + x 1` for the parabolic equality problem. -/
def objective (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(2 : ℝ) * x 0 + x 1

/-- The signed residual `x 1 - (x 0)^2` of the parabolic equality constraint. -/
def constraint (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 1 - (x 0) ^ (2 : ℕ)

/-- The linear objective on the parabola `x 1 = (x 0)^2`, represented by one equality
constraint and no inequality constraints. -/
def problem : MixedConstraintProblem 2 1 where
  eqCount := 1
  eqCount_le := le_rfl
  objective := objective
  constraint := fun _ ↦ constraint

/-- The feasible point `(1, 1)` minimizing the linear objective on the parabola. -/
def optimizer : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)

/-- The explicit path `(1, 1 - 1 / (2 * σ))`, which minimizes the unconstrained
Courant quadratic penalty for each positive `σ`. -/
def penaltyMinimizer (σ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 - 1 / (2 * σ))

/-- A point is feasible exactly when it lies on the parabola `x 1 = (x 0)^2`. -/
theorem mem_feasibleSet_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ problem.feasibleSet ↔ x 1 = (x 0) ^ (2 : ℕ) := by
  -- The single equality coordinate is the only feasibility condition for this problem.
  rw [MixedConstraintProblem.mem_feasibleSet_iff]
  constructor
  · rintro ⟨hEq, _⟩
    exact sub_eq_zero.mp (hEq 0 (by decide))
  · intro hx
    constructor
    · intro i _
      exact sub_eq_zero.mpr hx
    · intro i hi
      exact (Nat.not_le_of_gt i.isLt hi).elim

/-- For positive `σ`, the Courant quadratic penalty evaluates to
`-2 * x 0 + x 1 + σ * (x 1 - (x 0)^2)^2` at `x`. -/
theorem quadratic_apply
    (σ : ℝ) (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin 2)) :
    (MixedPenalty.quadratic problem σ hσ).toFun x =
      objective x +
        σ * (constraint x) ^ (2 : ℕ) := by
  -- The violation vector has a single equality coordinate, namely the parabolic constraint value.
  rw [MixedPenalty.quadratic_apply]
  have hViolation :
      problem.constraintViolation x =
        EuclideanSpace.single 0 (constraint x) := by
    ext i
    fin_cases i
    simp [MixedConstraintProblem.constraintViolation, problem]
  -- Once the violation vector is normalized to a single coordinate, the norm square is scalar.
  rw [hViolation, PiLp.norm_single]
  simp [problem, objective, Real.norm_eq_abs]

/-- For positive `σ`, the Courant quadratic penalty is the sum of the squared
horizontal displacement from `x 0 = 1` and the weighted squared shifted constraint residual,
plus the constant `-1 - 1 / (4 * σ)`. -/
lemma quadratic_eq_completedSquare
    (σ : ℝ) (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin 2)) :
    (MixedPenalty.quadratic problem σ hσ).toFun x =
      (x 0 - 1) ^ (2 : ℕ) +
        σ * (constraint x + 1 / (2 * σ)) ^ (2 : ℕ) -
        1 - 1 / (4 * σ) := by
  -- Rewrite to the scalar formula, then complete the square in `x 0` and the
  -- constraint residual.
  rw [quadratic_apply]
  have hσ0 : σ ≠ 0 := ne_of_gt hσ
  unfold objective constraint
  field_simp [hσ0]
  ring

/-- On the feasible parabola `x 1 = (x 0)^2`, the objective reduces to the
one-variable square `(x 0 - 1)^2 - 1`. -/
lemma objective_eq_completedSquare_of_feasible
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ problem.feasibleSet) :
    problem.objective x = (x 0 - 1) ^ (2 : ℕ) - 1 := by
  -- Feasibility replaces `x 1` by `(x 0)^2`, leaving a single completed square.
  rw [mem_feasibleSet_iff] at hx
  simp [problem, objective, hx]
  ring

/-- For every positive `σ`, the Courant quadratic penalty of the parabolic equality
problem attains its global minimum at `(1, 1 - 1 / (2 * σ))`. -/
theorem quadratic_isMinOn
    (σ : ℝ) (hσ : 0 < σ) :
    IsMinOn
      (MixedPenalty.quadratic problem σ hσ).toFun
      Set.univ
      (penaltyMinimizer σ) := by
  -- On `Set.univ`, minimization is the pointwise lower-bound inequality.
  rw [isMinOn_univ_iff]
  intro x
  calc
    (MixedPenalty.quadratic problem σ hσ).toFun
        (penaltyMinimizer σ)
        = -1 - 1 / (4 * σ) := by
          -- The explicit candidate kills both squares in the completed-square formula.
          rw [quadratic_eq_completedSquare]
          norm_num [penaltyMinimizer, constraint, PiLp.add_apply, PiLp.single_apply]
    _ ≤ (x 0 - 1) ^ (2 : ℕ) +
          σ * (constraint x + 1 / (2 * σ)) ^ (2 : ℕ) -
            1 - 1 / (4 * σ) := by
          -- The remaining terms are nonnegative squares with a nonnegative coefficient `σ`.
          have hFirst : 0 ≤ (x 0 - 1) ^ (2 : ℕ) := sq_nonneg (x 0 - 1)
          have hSecond :
              0 ≤ σ * (constraint x + 1 / (2 * σ)) ^ (2 : ℕ) :=
            mul_nonneg hσ.le (sq_nonneg _)
          nlinarith
    _ = (MixedPenalty.quadratic problem σ hσ).toFun x := by
          rw [quadratic_eq_completedSquare]

/-- The linear objective on the parabola attains its minimum at `(1, 1)`. -/
theorem isMinOn_optimizer :
    IsMinOn
      problem.objective
      problem.feasibleSet
      optimizer := by
  -- On the feasible parabola, the objective is the one-variable square `(x 0 - 1)^2 - 1`.
  rw [isMinOn_iff]
  intro x hx
  calc
    problem.objective optimizer = -1 := by
      norm_num [problem, objective, optimizer, PiLp.add_apply, PiLp.single_apply]
    _ ≤ (x 0 - 1) ^ (2 : ℕ) - 1 := by
      have hsquare : 0 ≤ (x 0 - 1) ^ (2 : ℕ) := sq_nonneg (x 0 - 1)
      nlinarith
    _ = problem.objective x := by
      symm
      exact objective_eq_completedSquare_of_feasible hx

/-- The objective value at the constrained optimizer `(1, 1)` is `-1`. -/
theorem objective_optimizer :
    problem.objective optimizer = -1 := by
  -- Evaluate the explicit optimizer in the concrete linear objective.
  norm_num [problem, objective, optimizer, PiLp.add_apply, PiLp.single_apply]

/-- For every real `σ`, the explicit penalty path is the constrained optimizer
minus the vertical shift `(1 / (2 * σ)) e₁`. -/
lemma penaltyMinimizer_eq_optimizer_sub (σ : ℝ) :
    penaltyMinimizer σ =
      optimizer - (1 / (2 * σ)) • EuclideanSpace.single 1 (1 : ℝ) := by
  -- Compare the two explicit points coordinatewise; only the second coordinate moves.
  ext i
  fin_cases i <;>
    norm_num [penaltyMinimizer, optimizer, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]

/-- The Courant quadratic penalty minimizers converge to the constrained optimizer
`(1, 1)` as `σ → +∞`. -/
theorem tendsto_penaltyMinimizer :
    Tendsto penaltyMinimizer atTop
      (nhds optimizer) := by
  -- Rewrite the explicit minimizer as a fixed point minus a scalar vertical shift tending to zero.
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hInv :
      Tendsto (fun σ : ℝ ↦ 1 / (2 * σ)) atTop (nhds 0) := by
    -- Factor `1 / (2 * σ)` as a constant multiple of `σ⁻¹`.
    simpa [one_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      ((tendsto_inv_atTop_zero : Tendsto (fun σ : ℝ ↦ σ⁻¹) atTop (nhds 0)).const_mul
        ((1 : ℝ) / 2))
  have hShift :
      Tendsto
        (fun σ : ℝ ↦ (1 / (2 * σ)) • e1)
        atTop
        (nhds ((0 : ℝ) • e1)) :=
    hInv.smul_const e1
  have hAffine :
      Tendsto
        (fun σ : ℝ ↦
          optimizer -
            (1 / (2 * σ)) • e1)
        atTop
        (nhds
          (optimizer -
            (0 : ℝ) • e1)) :=
    tendsto_const_nhds.sub hShift
  have hPenaltyEq :
      penaltyMinimizer =
        fun σ : ℝ ↦ optimizer - (1 / (2 * σ)) • e1 := by
    funext σ
    simp [penaltyMinimizer_eq_optimizer_sub, e1]
  rw [hPenaltyEq]
  simpa [e1] using hAffine

namespace LinearSum

/-- The objective that sums the two coordinates of a point in the plane. -/
def objective (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 + x 1

/-- The sum of the two coordinates on the parabola `x 1 = (x 0)^2`, represented
by one equality constraint and no inequality constraints. -/
def problem : MixedConstraintProblem 2 1 where
  eqCount := 1
  eqCount_le := le_rfl
  objective := objective
  constraint := fun _ ↦ constraint

/-- The constrained optimizer `(-1 / 2, 1 / 4)` of the coordinate sum on the parabola. -/
def optimizer : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (-((1 : ℝ) / 2)) +
    EuclideanSpace.single 1 ((1 : ℝ) / 4)

/-- The vertical shift direction `(0, 1 / 2)` of the quadratic penalty path. -/
def penaltyShift : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 1 ((1 : ℝ) / 2)

/-- The explicit penalty path `(-1 / 2, 1 / 4 - (1 / 2) / σ)` for the coordinate-sum
objective. The formula is defined for every real `σ`. -/
def penaltyMinimizer (σ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (-((1 : ℝ) / 2)) +
    EuclideanSpace.single 1 ((1 : ℝ) / 4 - ((1 : ℝ) / 2) / σ)

/-- A point is feasible for the coordinate-sum problem exactly when `x 1 = (x 0)^2`. -/
theorem mem_feasibleSet_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ problem.feasibleSet ↔ x 1 = (x 0) ^ (2 : ℕ) := by
  rw [MixedConstraintProblem.mem_feasibleSet_iff]
  constructor
  · rintro ⟨hEq, _⟩
    exact sub_eq_zero.mp (hEq 0 (by decide))
  · intro hx
    constructor
    · intro i _
      exact sub_eq_zero.mpr hx
    · intro i hi
      exact (Nat.not_le_of_gt i.isLt hi).elim

/-- For positive `σ`, the quadratic penalty is the squared horizontal displacement from
`-1 / 2` plus the weighted squared shifted residual and the constant `-1 / 4 - 1 / (4 * σ)`. -/
private lemma quadratic_eq_completedSquare
    (σ : ℝ) (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin 2)) :
    (MixedPenalty.quadratic problem σ hσ).toFun x =
      (x 0 + 1 / 2) ^ (2 : ℕ) +
        σ * (constraint x + 1 / (2 * σ)) ^ (2 : ℕ) -
        1 / 4 - 1 / (4 * σ) := by
  rw [MixedPenalty.quadratic_apply]
  have hViolation : problem.constraintViolation x = EuclideanSpace.single 0 (constraint x) := by
    ext i
    fin_cases i
    simp [MixedConstraintProblem.constraintViolation, problem]
  rw [hViolation, PiLp.norm_single]
  simp [problem, objective, constraint, Real.norm_eq_abs]
  field_simp [hσ.ne']
  ring

/-- For every positive `σ`, the exponent-two penalty objective for the coordinate-sum
problem attains its global minimum at `(-1 / 2, 1 / 4 - (1 / 2) / σ)`. -/
theorem isMinOn_penaltyMinimizer (σ : ℝ) (hσ : 0 < σ) :
    IsMinOn (problem.powerPenaltyObjective σ (2 : ℝ)) Set.univ (penaltyMinimizer σ) := by
  rw [isMinOn_univ_iff, problem.powerPenaltyObjective_eq_quadratic σ hσ]
  intro x
  calc
    (MixedPenalty.quadratic problem σ hσ).toFun (penaltyMinimizer σ) =
        -1 / 4 - 1 / (4 * σ) := by
      rw [quadratic_eq_completedSquare]
      -- Both squares vanish at the explicit penalty minimizer.
      have hFirst : penaltyMinimizer σ 0 + 1 / 2 = 0 := by
        norm_num [penaltyMinimizer, PiLp.add_apply, PiLp.single_apply]
      have hSecond : constraint (penaltyMinimizer σ) + 1 / (2 * σ) = 0 := by
        norm_num [constraint, penaltyMinimizer, PiLp.add_apply, PiLp.single_apply]
        field_simp [hσ.ne']
        ring
      rw [hFirst, hSecond]
      ring
    _ ≤ (x 0 + 1 / 2) ^ (2 : ℕ) +
          σ * (constraint x + 1 / (2 * σ)) ^ (2 : ℕ) -
          1 / 4 - 1 / (4 * σ) := by
      have hSquare₁ : 0 ≤ (x 0 + 1 / 2) ^ (2 : ℕ) := sq_nonneg _
      have hSquare₂ : 0 ≤ σ * (constraint x + 1 / (2 * σ)) ^ (2 : ℕ) :=
        mul_nonneg hσ.le (sq_nonneg _)
      linarith
    _ = (MixedPenalty.quadratic problem σ hσ).toFun x := by
      rw [quadratic_eq_completedSquare]

/-- For every real `σ`, the explicit penalty point is the constrained optimizer
minus `1 / σ` times the vertical shift direction. -/
theorem penaltyMinimizer_eq_optimizer_sub (σ : ℝ) :
    penaltyMinimizer σ = optimizer - (1 / σ) • penaltyShift := by
  ext i
  fin_cases i <;>
    norm_num [penaltyMinimizer, optimizer, penaltyShift, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- On the feasible parabola, the coordinate sum is the completed square
`(x 0 + 1 / 2)^2 - 1 / 4`. -/
private lemma objective_eq_completedSquare_of_feasible
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ problem.feasibleSet) :
    problem.objective x = (x 0 + 1 / 2) ^ (2 : ℕ) - 1 / 4 := by
  rw [mem_feasibleSet_iff] at hx
  change x 0 + x 1 = (x 0 + 1 / 2) ^ (2 : ℕ) - 1 / 4
  rw [hx]
  ring

/-- The coordinate sum on the feasible parabola attains its minimum at `(-1 / 2, 1 / 4)`. -/
theorem isMinOn_optimizer : IsMinOn problem.objective problem.feasibleSet optimizer := by
  rw [isMinOn_iff]
  intro x hx
  calc
    problem.objective optimizer = -1 / 4 := by
      norm_num [problem, objective, optimizer, PiLp.add_apply, PiLp.single_apply]
    _ ≤ (x 0 + 1 / 2) ^ (2 : ℕ) - 1 / 4 := by
      have hSquare : 0 ≤ (x 0 + 1 / 2) ^ (2 : ℕ) := sq_nonneg _
      linarith
    _ = problem.objective x := (objective_eq_completedSquare_of_feasible hx).symm

/-- The constrained optimizer `(-1 / 2, 1 / 4)` lies on the feasible parabola. -/
theorem optimizer_mem_feasibleSet : optimizer ∈ problem.feasibleSet := by
  rw [mem_feasibleSet_iff]
  norm_num [optimizer, PiLp.add_apply, PiLp.single_apply]

/-- A feasible point whose coordinate sum equals the optimizer's is the optimizer itself. -/
private lemma eq_optimizer_of_mem_of_objective_eq
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ problem.feasibleSet)
    (hObj : problem.objective x = problem.objective optimizer) :
    x = optimizer := by
  have hOptimizerValue : problem.objective optimizer = -1 / 4 := by
    norm_num [problem, objective, optimizer, PiLp.add_apply, PiLp.single_apply]
  have hSquareZero : (x 0 + 1 / 2) ^ (2 : ℕ) = 0 := by
    rw [objective_eq_completedSquare_of_feasible hx, hOptimizerValue] at hObj
    linarith
  have hx0 : x 0 = -1 / 2 := by
    have hZero : x 0 + 1 / 2 = 0 := sq_eq_zero_iff.mp hSquareZero
    linarith
  have hx1 : x 1 = 1 / 4 := by
    have hFeasible := (mem_feasibleSet_iff x).1 hx
    rw [hx0] at hFeasible
    norm_num at hFeasible
    linarith
  ext i
  fin_cases i
  · calc
      x 0 = -1 / 2 := hx0
      _ = optimizer 0 := by norm_num [optimizer, PiLp.add_apply, PiLp.single_apply]
  · simpa [optimizer, PiLp.add_apply, PiLp.single_apply] using hx1

/-- Every feasible minimizer of the coordinate sum on the parabola equals
`(-1 / 2, 1 / 4)`. -/
theorem eq_optimizer_of_isMinOn
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ problem.feasibleSet)
    (hmin : IsMinOn problem.objective problem.feasibleSet x) :
    x = optimizer := by
  have hxLe := (isMinOn_iff.mp hmin) optimizer optimizer_mem_feasibleSet
  have hOptimizerLe := (isMinOn_iff.mp isMinOn_optimizer) x hx
  exact eq_optimizer_of_mem_of_objective_eq hx (le_antisymm hxLe hOptimizerLe)

end LinearSum

end ReasLib.Optimization.ParabolicPenalty

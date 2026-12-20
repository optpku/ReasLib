/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.AbsLogSumExp
public import ReasLib.Optimization.Constraints.ExactPenalty
import Mathlib.Tactic.Ring

/-!
# Log-sum-exp penalties for mixed constraints

The penalty applies log-sum-exp to the absolute coordinates of the signed constraint
violation vector. The uncentered expression bounds each absolute violation from above.
Centering subtracts the logarithm of the number of constraints from the kernel, so the
uncentered penalized objective differs from the centered one by a constant and equals
the original objective plus that constant at feasible points.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 10.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ReasLib.Optimization.Constraints

open Analysis.Convex (logSumExpAbs logSumExpAbs_eq logSumExpAbs_zero
  centeredLogSumExpAbs centeredLogSumExpAbs_eq abs_apply_le_logSumExpAbs)

variable {n m : ℕ}

namespace MixedPenalty

/-- For a positive weight `σ`, the centered log-sum-exp penalty bundle has penalty term
`c ↦ σ * centeredLogSumExpAbs c`. -/
def logSumExp (problem : MixedConstraintProblem n m) (σ : ℝ) (hσ : 0 < σ) :
    MixedPenalty problem :=
  nonsmoothExact problem centeredLogSumExpAbs σ hσ

/-- The centered log-sum-exp penalty adds the weighted centered kernel of the signed
constraint violation to the objective. -/
@[simp] theorem logSumExp_apply
    (problem : MixedConstraintProblem n m) (σ : ℝ) (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (logSumExp problem σ hσ).toFun x =
      problem.objective x + σ * centeredLogSumExpAbs (problem.constraintViolation x) := by
  rw [logSumExp, nonsmoothExact_apply, problem.nonsmoothExactPenalty_apply]

end MixedPenalty

namespace MixedConstraintProblem

/-- The uncentered log-sum-exp objective replaces the supremum norm of the signed constraint
violation by its absolute-coordinate log-sum-exp, scaled by any real weight `σ`. -/
def logSumExpPenalty (problem : MixedConstraintProblem n m) (σ : ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  problem.nonsmoothExactPenalty logSumExpAbs σ

/-- At `x`, the uncentered log-sum-exp objective adds `σ` times the logarithm of the sum
of the exponentials of the absolute violation coordinates to the original objective. -/
@[simp] theorem logSumExpPenalty_apply
    (problem : MixedConstraintProblem n m) (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    problem.logSumExpPenalty σ x =
      problem.objective x + σ * Real.log (∑ i : Fin m, Real.exp |problem.constraintViolation x i|) := by
  rw [logSumExpPenalty, problem.nonsmoothExactPenalty_apply, logSumExpAbs_eq]

/-- For any real weight `σ`, the uncentered log-sum-exp objective equals the objective with
centered kernel plus the constant offset `σ * log m`. -/
theorem logSumExpPenalty_eq_nonsmoothExactPenalty_add_log_card
    (problem : MixedConstraintProblem n m) (σ : ℝ) :
    problem.logSumExpPenalty σ =
      fun x ↦ problem.nonsmoothExactPenalty centeredLogSumExpAbs σ x + σ * Real.log (m : ℝ) := by
  funext x
  simp only [logSumExpPenalty, nonsmoothExactPenalty_apply, centeredLogSumExpAbs_eq]
  ring

/-- For a positive weight `σ`, the uncentered log-sum-exp objective equals the evaluation of
the centered penalty bundle plus the constant offset `σ * log m`. -/
theorem logSumExpPenalty_eq_logSumExp_add_log_card
    (problem : MixedConstraintProblem n m) (σ : ℝ) (hσ : 0 < σ) :
    problem.logSumExpPenalty σ =
      fun x ↦ (MixedPenalty.logSumExp problem σ hσ).toFun x + σ * Real.log (m : ℝ) := by
  funext x
  simpa only [MixedPenalty.logSumExp_apply, nonsmoothExactPenalty_apply] using
    congrFun (problem.logSumExpPenalty_eq_nonsmoothExactPenalty_add_log_card σ) x

/-- If the signed constraint violation vanishes at `x`, the uncentered log-sum-exp objective
equals the original objective plus the constant offset `σ * log m`. -/
theorem logSumExpPenalty_eq_objective_add_log_card_of_violation_zero
    (problem : MixedConstraintProblem n m) (σ : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : problem.constraintViolation x = 0) :
    problem.logSumExpPenalty σ x = problem.objective x + σ * Real.log (m : ℝ) := by
  rw [logSumExpPenalty, problem.nonsmoothExactPenalty_apply, hx, logSumExpAbs_zero]

/-- At every feasible point, the uncentered log-sum-exp objective equals the original
objective plus the constant offset `σ * log m`. -/
theorem logSumExpPenalty_eq_objective_add_log_card_of_mem
    (problem : MixedConstraintProblem n m) (σ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ problem.feasibleSet) :
    problem.logSumExpPenalty σ x = problem.objective x + σ * Real.log (m : ℝ) :=
  problem.logSumExpPenalty_eq_objective_add_log_card_of_violation_zero σ
    ((problem.mem_iff_constraintViolation_eq_zero x).mp hx)

/-- The absolute value of each signed constraint-violation coordinate is at most the
absolute-coordinate log-sum-exp of the violation vector. -/
theorem abs_constraintViolation_le_logSumExpAbs
    (problem : MixedConstraintProblem n m) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    |problem.constraintViolation x i| ≤ logSumExpAbs (problem.constraintViolation x) :=
  abs_apply_le_logSumExpAbs (problem.constraintViolation x) i

end MixedConstraintProblem

end ReasLib.Optimization.Constraints

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.InteriorPoint
public import Mathlib.Order.Filter.Extr

/-!
# Interior-point penalty iterations

Starting from a strictly feasible point and a positive parameter, each active
stage chooses a global minimizer of the barrier objective on the strictly
feasible set and uses it as the next iterate. The run stops when the
scaled barrier sum at that point is at most the prescribed tolerance.
Otherwise the next stage multiplies the parameter by ten.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 10.3.
-/

@[expose] public section

noncomputable section

variable {Point : Type*} {ι : Type*} [Fintype ι]

/-- A one-based run of the interior-point penalty method on a decision space `Point` with
finitely many inequality constraints indexed by `ι`. The run starts at a strictly feasible
point with positive penalty parameter `σ₁` and uses a nonnegative tolerance `ε`.
At every active stage `k ≥ 1`, the selected point has penalty objective value at most that
of every strictly feasible point for parameter `σ_k`, and becomes the next iterate
`x_(k+1)`. The next stage is active exactly when stage `k` is active and the stopping
inequality `(1 / σ_k) * ∑ i, h (cᵢ(x_(k+1))) ≤ ε` fails. On continuation the parameter
is updated by `σ_(k+1) = 10 * σ_k`. -/
structure InteriorPointPenaltyFunctionMethod (Point : Type*) (ι : Type*) [Fintype ι]
    extends InteriorPointPenaltyProblem Point ι where
  tolerance : ℝ
  toleranceNonneg : 0 ≤ tolerance
  initialPoint : Point
  initialPoint_mem_strictFeasibleSet :
    initialPoint ∈ toInteriorPointPenaltyProblem.strictFeasibleSet
  initialPenaltyParameter : ℝ
  initialPenaltyParameterPos : 0 < initialPenaltyParameter
  active : ℕ → Prop
  iterate : ℕ → Point
  penaltyParameter : ℕ → ℝ
  subproblemSolution : ℕ → Point
  active_one : active 1
  iterate_one : iterate 1 = initialPoint
  penaltyParameter_one : penaltyParameter 1 = initialPenaltyParameter
  subproblemSolution_spec (k : ℕ) (_ : 1 ≤ k) (_ : active k) :
    IsMinOn
      (toInteriorPointPenaltyProblem.penaltyFunction (penaltyParameter k))
      toInteriorPointPenaltyProblem.strictFeasibleSet
      (subproblemSolution k)
  iterate_succ (k : ℕ) (_ : 1 ≤ k) (_ : active k) :
    iterate (k + 1) = subproblemSolution k
  active_succ_iff (k : ℕ) (_ : 1 ≤ k) :
    active (k + 1) ↔
      active k ∧
        ¬ ((1 / penaltyParameter k) *
              toInteriorPointPenaltyProblem.barrierSum (iterate (k + 1)) ≤
            tolerance)
  penaltyParameter_update (k : ℕ) (_ : 1 ≤ k) (_ : active k) (_ : active (k + 1)) :
    penaltyParameter (k + 1) = 10 * penaltyParameter k

namespace InteriorPointPenaltyFunctionMethod

/-- The scaled barrier budget at stage `k` is `(1 / σ_k) * ∑ i, h (cᵢ(x_(k+1)))`,
evaluated at the recorded next iterate with the current penalty parameter. -/
def barrierBudgetAt (method : InteriorPointPenaltyFunctionMethod Point ι) (k : ℕ) : ℝ :=
  (1 / method.penaltyParameter k) *
    method.toInteriorPointPenaltyProblem.barrierSum (method.iterate (k + 1))

/-- The stage budget is the barrier sum at the next iterate scaled by the reciprocal of the
current penalty parameter. -/
theorem barrierBudgetAt_eq
    (method : InteriorPointPenaltyFunctionMethod Point ι) (k : ℕ) :
    method.barrierBudgetAt k =
      (1 / method.penaltyParameter k) *
        method.toInteriorPointPenaltyProblem.barrierSum (method.iterate (k + 1)) :=
  rfl

/-- The stopping test at index `k` is the inequality
`(1 / σ_k) * ∑ i, h (cᵢ(x_(k+1))) ≤ ε` on the recorded next iterate.
The test is defined at every natural index. -/
def terminatedAt (method : InteriorPointPenaltyFunctionMethod Point ι) (k : ℕ) : Prop :=
  method.barrierBudgetAt k ≤ method.tolerance

/-- The stopping test at stage `k` holds exactly when the scaled barrier budget is at most
the tolerance. -/
theorem terminatedAt_iff_barrierBudgetAt_le
    (method : InteriorPointPenaltyFunctionMethod Point ι) (k : ℕ) :
    method.terminatedAt k ↔ method.barrierBudgetAt k ≤ method.tolerance :=
  Iff.rfl

/-- The stopping test at stage `k` holds exactly when the barrier sum at the next iterate,
scaled by the reciprocal of the current penalty parameter, is at most the tolerance. -/
theorem terminatedAt_iff (method : InteriorPointPenaltyFunctionMethod Point ι) (k : ℕ) :
    method.terminatedAt k ↔
      (1 / method.penaltyParameter k) *
          method.toInteriorPointPenaltyProblem.barrierSum (method.iterate (k + 1)) ≤
        method.tolerance := by
  rw [terminatedAt_iff_barrierBudgetAt_le, barrierBudgetAt_eq]

/-- After an active stage `k ≥ 1`, the next stage is active exactly when the stopping test
at stage `k` fails. -/
theorem active_succ_iff_not_terminatedAt
    (method : InteriorPointPenaltyFunctionMethod Point ι) {k : ℕ} (hk : 1 ≤ k)
    (hactive : method.active k) :
    method.active (k + 1) ↔ ¬ method.terminatedAt k := by
  simpa [terminatedAt, barrierBudgetAt, hactive] using method.active_succ_iff k hk

/-- For `k ≥ 1`, activity at stage `k + 1` implies activity at stage `k`. -/
theorem active_of_active_succ
    (method : InteriorPointPenaltyFunctionMethod Point ι) {k : ℕ} (hk : 1 ≤ k)
    (hactive_succ : method.active (k + 1)) :
    method.active k :=
  (method.active_succ_iff k hk).1 hactive_succ |>.1

/-- At each active stage `k ≥ 1`, the next iterate is the selected penalty subproblem
solution `x(σ_k)`. -/
theorem iterate_succ_eq_subproblemSolution
    (method : InteriorPointPenaltyFunctionMethod Point ι) {k : ℕ} (hk : 1 ≤ k)
    (hactive : method.active k) :
    method.iterate (k + 1) = method.subproblemSolution k :=
  method.iterate_succ k hk hactive

/-- At an active stage `k ≥ 1`, the selected point has penalty objective value at most that
of every strictly feasible point for the current parameter `σ_k`. -/
theorem subproblemSolution_isMinimizer
    (method : InteriorPointPenaltyFunctionMethod Point ι) {k : ℕ} (hk : 1 ≤ k)
    (hactive : method.active k) :
    IsMinOn
      (method.toInteriorPointPenaltyProblem.penaltyFunction (method.penaltyParameter k))
      method.toInteriorPointPenaltyProblem.strictFeasibleSet
      (method.subproblemSolution k) :=
  method.subproblemSolution_spec k hk hactive

/-- At an active stage `k ≥ 1` where the stopping test fails, the next penalty parameter is
ten times the current one. -/
theorem penaltyParameter_update_eq
    (method : InteriorPointPenaltyFunctionMethod Point ι) {k : ℕ} (hk : 1 ≤ k)
    (hactive : method.active k)
    (hstop : ¬ method.terminatedAt k) :
    method.penaltyParameter (k + 1) = 10 * method.penaltyParameter k := by
  exact method.penaltyParameter_update k hk hactive <|
    (method.active_succ_iff_not_terminatedAt hk hactive).2 hstop

end InteriorPointPenaltyFunctionMethod

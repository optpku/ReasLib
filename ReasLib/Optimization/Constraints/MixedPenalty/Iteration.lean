module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

public import ReasLib.Optimization.Constraints.MixedPenalty.Power
public import Mathlib.Order.Filter.Extr

/-!
# Iteration of the power-penalty method

A run for mixed equality and inequality constraints records a global minimizer of the
power-penalty subproblem at each reached stage. The method stops when the selected point's
violation norm is within tolerance. Otherwise it uses the selected point as the next
iterate and multiplies the penalty parameter by ten. The reached stages form a contiguous
prefix and no later stage is reached after termination.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 10.
-/

@[expose] public section

open ReasLib.Optimization.Constraints (MixedConstraintProblem MixedPenalty)

noncomputable section

/-- A one-based run of the simple power-penalty method for a mixed equality and inequality
constraint problem. The run records a positive exponent `α`, an initial point `x₁ ∈ ℝ^n`,
an initial penalty parameter `σ₁ > 0`, and a tolerance `ε ≥ 0`. Stage one is reached.
At each reached stage `k ≥ 1`, the recorded solution `x(σ_k)` globally minimizes the
power-penalty objective with parameter `σ_k > 0` and exponent `α`. The current iterate
`x_k` is the stage starting point. The run stops when the norm of the constraint violation
at the selected solution is at most `ε`. Otherwise it sets `x_(k+1) = x(σ_k)`, multiplies
`σ_k` by ten, and reaches stage `k + 1`. The reached positive stages form a contiguous prefix. -/
structure SimplePenaltyFunctionMethod (n m : ℕ) where
  toMixedConstraintProblem : MixedConstraintProblem n m
  penaltyExponent : ℝ
  penaltyExponentPos : 0 < penaltyExponent
  tolerance : ℝ
  toleranceNonneg : 0 ≤ tolerance
  initialPoint : EuclideanSpace ℝ (Fin n)
  initialPenaltyParameter : ℝ
  initialPenaltyParameterPos : 0 < initialPenaltyParameter
  reached : ℕ → Prop
  iterate : ℕ → EuclideanSpace ℝ (Fin n)
  penaltyParameter : ℕ → ℝ
  penaltyParameterPos (k : ℕ) (_ : 1 ≤ k) (_ : reached k) : 0 < penaltyParameter k
  subproblemSolution : ℕ → EuclideanSpace ℝ (Fin n)
  reached_one : reached 1
  iterate_one : iterate 1 = initialPoint
  penaltyParameter_one : penaltyParameter 1 = initialPenaltyParameter
  subproblemSolution_spec (k : ℕ) (_ : 1 ≤ k) (_ : reached k) :
    IsMinOn
      (toMixedConstraintProblem.powerPenaltyObjective (penaltyParameter k) penaltyExponent)
      Set.univ
      (subproblemSolution k)
  stop_or_step (k : ℕ) (_ : 1 ≤ k) (_ : reached k) :
    ‖toMixedConstraintProblem.constraintViolation (subproblemSolution k)‖ ≤ tolerance ∨
      iterate (k + 1) = subproblemSolution k ∧
        penaltyParameter (k + 1) = 10 * penaltyParameter k
  reached_succ_iff (k : ℕ) (_ : 1 ≤ k) :
    reached (k + 1) ↔
      reached k ∧
        ¬ (‖toMixedConstraintProblem.constraintViolation (subproblemSolution k)‖ ≤ tolerance)

namespace SimplePenaltyFunctionMethod

variable {n m : ℕ}

section

variable (method : SimplePenaltyFunctionMethod n m)

/-- At each reached stage `k ≥ 1`, the recorded solution globally minimizes the power-penalty
objective for the stage parameter and run exponent. -/
theorem subproblemSolution_isMinimizer
    {k : ℕ} (hk : 1 ≤ k) (hreached : method.reached k) :
    IsMinOn
      (method.toMixedConstraintProblem.powerPenaltyObjective
        (method.penaltyParameter k) method.penaltyExponent)
      Set.univ
      (method.subproblemSolution k) :=
  method.subproblemSolution_spec k hk hreached

/-- At each reached stage `k ≥ 1`, the recorded solution globally minimizes the evaluation
of the bundled power penalty with the stage parameter and run exponent. -/
theorem subproblemSolution_isMinimizer_power
    {k : ℕ} (hk : 1 ≤ k) (hreached : method.reached k) :
    IsMinOn
      (MixedPenalty.power
        method.toMixedConstraintProblem
        method.penaltyExponent
        method.penaltyExponentPos
        (method.penaltyParameter k)
        (method.penaltyParameterPos k hk hreached)).toFun
      Set.univ
      (method.subproblemSolution k) := by
  rw [← method.toMixedConstraintProblem.powerPenaltyObjective_eq_power
    method.penaltyExponent method.penaltyExponentPos
    (method.penaltyParameter k) (method.penaltyParameterPos k hk hreached)]
  exact method.subproblemSolution_isMinimizer hk hreached

end

/-- The stopping test at index `k` holds when the constraint-violation norm of the recorded
subproblem solution is at most the tolerance. -/
def terminatedAt (method : SimplePenaltyFunctionMethod n m) (k : ℕ) : Prop :=
  ‖method.toMixedConstraintProblem.constraintViolation (method.subproblemSolution k)‖ ≤
    method.tolerance

/-- The stopping test at index `k` is equivalent to the constraint-violation norm of the
recorded solution being at most the tolerance. -/
theorem terminatedAt_iff
    (method : SimplePenaltyFunctionMethod n m) (k : ℕ) :
    method.terminatedAt k ↔
      ‖method.toMixedConstraintProblem.constraintViolation (method.subproblemSolution k)‖ ≤
        method.tolerance :=
  Iff.rfl

/-- For `k ≥ 1`, stage `k + 1` is reached exactly when stage `k` is reached and its stopping
test fails. -/
theorem reached_succ_iff_not_terminatedAt
    (method : SimplePenaltyFunctionMethod n m) {k : ℕ} (hk : 1 ≤ k) :
    method.reached (k + 1) ↔ method.reached k ∧ ¬ method.terminatedAt k := by
  simpa [terminatedAt] using method.reached_succ_iff k hk

/-- For `k ≥ 1`, reachability of stage `k + 1` implies reachability of stage `k`. -/
theorem reached_of_reached_succ
    (method : SimplePenaltyFunctionMethod n m) {k : ℕ} (hk : 1 ≤ k)
    (hreached : method.reached (k + 1)) :
    method.reached k :=
  (method.reached_succ_iff_not_terminatedAt hk).1 hreached |>.1

/-- For `k ≥ 1`, an unreachable stage `k` has an unreachable successor. -/
private theorem notReachedSuccOfNotReached
    (method : SimplePenaltyFunctionMethod n m) {k : ℕ} (hk : 1 ≤ k)
    (hnotReached : ¬ method.reached k) :
    ¬ method.reached (k + 1) := by
  intro hreachedSucc
  -- Reachability is predecessor-closed, so a reached successor would force stage `k` to exist.
  exact hnotReached (method.reached_of_reached_succ hk hreachedSucc)

/-- For `k ≥ 1`, satisfaction of the stopping test at stage `k` rules out reachability of
stage `k + 1`. -/
private theorem notReachedNextOfTerminatedAt
    (method : SimplePenaltyFunctionMethod n m) {k : ℕ} (hk : 1 ≤ k)
    (hterm : method.terminatedAt k) :
    ¬ method.reached (k + 1) := by
  intro hreachedSucc
  -- The successor-stage criterion turns a hypothetical next stage into `¬ terminatedAt k`.
  exact ((method.reached_succ_iff_not_terminatedAt hk).1 hreachedSucc).2 hterm

/-- For `k ≥ 1`, if the stopping test holds at stage `k`, every stage `k + (t + 1)` is unreachable. -/
private theorem notReachedGapOfTerminatedAt
    (method : SimplePenaltyFunctionMethod n m) {k : ℕ} (hk : 1 ≤ k)
    (hterm : method.terminatedAt k) :
    ∀ t : ℕ, ¬ method.reached (k + (t + 1)) := by
  intro t
  induction t with
  | zero =>
      -- The first later stage is excluded directly by termination at stage `k`.
      simpa using method.notReachedNextOfTerminatedAt hk hterm
  | succ t ih =>
      have hstage : 1 ≤ k + (t + 1) := by
        -- Any index of the form `k + (t + 1)` is a valid predecessor stage for the reachability
        -- recursion.
        simpa [Nat.add_assoc] using Nat.succ_le_succ (Nat.zero_le (k + t))
      -- After one unreachable stage appears, predecessor-closure prevents the next stage too.
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        (method.notReachedSuccOfNotReached hstage ih)

/-- If the stopping test holds at a reached stage `k ≥ 1`, every stage `j > k` is unreachable. -/
theorem not_reached_of_terminatedAt
    (method : SimplePenaltyFunctionMethod n m) {k j : ℕ} (hk : 1 ≤ k)
    (hreached : method.reached k) (hterm : method.terminatedAt k) (hkj : k < j) :
    ¬ method.reached j := by
  -- First propagate the cutoff from stage `k + 1` to every later successor gap.
  have hgap : ∀ t : ℕ, ¬ method.reached (k + (t + 1)) :=
    method.notReachedGapOfTerminatedAt hk hterm
  let _ := hreached
  have hkSuccLe : k + 1 ≤ j := Nat.succ_le_of_lt hkj
  let t := j - (k + 1)
  have hj : j = k + (t + 1) := by
    -- Normalize a strict successor index `j` into the canonical gap form over stage `k`.
    calc
      j = (k + 1) + (j - (k + 1)) := (Nat.add_sub_of_le hkSuccLe).symm
      _ = k + (t + 1) := by
        simp [t, Nat.add_assoc, Nat.add_comm]
  -- The normalized later stage lies in the gap family already excluded by `hgap`.
  rw [hj]
  exact hgap t

/-- If the stopping test fails at a reached stage `k ≥ 1`, then the next iterate is updated to the
selected stage-`k` minimizer `x(σ_k)`. -/
theorem iterate_update_eq
    (method : SimplePenaltyFunctionMethod n m) {k : ℕ} (hk : 1 ≤ k)
    (hreached : method.reached k) (hactive : ¬ method.terminatedAt k) :
    method.iterate (k + 1) = method.subproblemSolution k := by
  rcases method.stop_or_step k hk hreached with hterm | hstep
  · exact (False.elim <| hactive hterm)
  · exact hstep.1

/-- If the stopping test fails at a reached stage `k ≥ 1`, then the next penalty parameter is
multiplied by `10`, so `σ_(k+1) = 10 * σ_k`. -/
theorem penaltyParameter_update_eq
    (method : SimplePenaltyFunctionMethod n m) {k : ℕ} (hk : 1 ≤ k)
    (hreached : method.reached k) (hactive : ¬ method.terminatedAt k) :
    method.penaltyParameter (k + 1) = 10 * method.penaltyParameter k := by
  rcases method.stop_or_step k hk hreached with hterm | hstep
  · exact (False.elim <| hactive hterm)
  · exact hstep.2

end SimplePenaltyFunctionMethod

module

public import ReasLib.Optimization.Constraints.ExactPenalty
public import Mathlib.Order.Filter.Extr

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

/-!
# Runs of the nonsmooth exact penalty method

At each reached stage the run records an unconstrained global minimizer of
the current penalty objective. It stops if the minimizer is feasible.
Otherwise that minimizer becomes the next iterate and the weight increases
by a factor of ten. The reached positive stages form a contiguous prefix.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 10.6.
-/

@[expose] public section

noncomputable section

namespace ReasLib.Optimization.Constraints.ExactPenalty

variable {n m : ℕ}

/-- A certified nonsmooth exact penalty run records a constrained problem
`problem`, a strong-distance penalty kernel `h`, an initial point `x₁`, and an initial penalty
parameter `σ₁ > 0`. It also records which stages are reached by the run, with
`reached 1`. For each reached stage `k ≥ 1`, it records the current iterate `x_k`, the penalty
parameter `σ_k`, the starting point used for the stage-`k` exact-penalty subproblem solve, and
a selected solution `x(σ_k)` of
`min_{x ∈ ℝ^n} problem.objective x + σ_k * h (problem.constraintViolation x)`.
At each reached positive stage, the recorded starting point for
the stage-`k` subproblem is exactly `x_k` and `x(σ_k)` globally minimizes the stage-`k`
nonsmooth exact penalty objective. The run stops when `problem.constraintViolation (x(σ_k)) = 0`. Otherwise it
updates `x_(k+1) = x(σ_k)` and `σ_(k+1) = 10 * σ_k`, and the next stage `k + 1` is reached
exactly when the stage-`k` stopping test fails. The reached positive stages form a contiguous prefix.
Once a reached positive stage terminates, no later stage is reached. -/
structure Run (n m : ℕ) where
  problem : MixedConstraintProblem n m
  penaltyKernel : EuclideanSpace ℝ (Fin m) → ℝ
  penaltyKernelStrong : IsStrongDistanceFunction penaltyKernel
  initialPoint : EuclideanSpace ℝ (Fin n)
  initialPenaltyParameter : ℝ
  initialPenaltyParameterPos : 0 < initialPenaltyParameter
  reached : ℕ → Prop
  iterate : ℕ → EuclideanSpace ℝ (Fin n)
  penaltyParameter : ℕ → ℝ
  penaltyParameterPos (k : ℕ) (_ : 1 ≤ k) (_ : reached k) : 0 < penaltyParameter k
  subproblemStartingPoint : ℕ → EuclideanSpace ℝ (Fin n)
  subproblemSolution : ℕ → EuclideanSpace ℝ (Fin n)
  reached_one : reached 1
  reached_pred (k : ℕ) (_ : 1 ≤ k) (_ : reached (k + 1)) : reached k
  iterate_one : iterate 1 = initialPoint
  penaltyParameter_one : penaltyParameter 1 = initialPenaltyParameter
  subproblemStartingPoint_spec (k : ℕ) (_ : 1 ≤ k) (_ : reached k) :
    subproblemStartingPoint k = iterate k
  subproblemSolution_spec (k : ℕ) (_ : 1 ≤ k) (_ : reached k) :
    IsMinOn
      (problem.nonsmoothExactPenalty penaltyKernel (penaltyParameter k))
      Set.univ
      (subproblemSolution k)
  stop_or_step (k : ℕ) (_ : 1 ≤ k) (_ : reached k) :
    problem.constraintViolation (subproblemSolution k) = 0 ∨
      iterate (k + 1) = subproblemSolution k ∧
        penaltyParameter (k + 1) = 10 * penaltyParameter k
  reached_succ_iff (k : ℕ) (_ : 1 ≤ k) (_ : reached k) :
    reached (k + 1) ↔ problem.constraintViolation (subproblemSolution k) ≠ 0

namespace Run

/-- The reached stage-`k` subproblem is the bundled nonsmooth exact penalty
function attached to `method.problem`, `method.penaltyKernel`, and `σ_k`. -/
def stagePenaltyFunction
    (method : Run n m) (k : ℕ) (hk : 1 ≤ k)
    (hreached : method.reached k) :
    MixedPenalty method.problem :=
  @MixedPenalty.nonsmoothExact n m
    method.problem
    method.penaltyKernel
    method.penaltyKernelStrong
    (method.penaltyParameter k)
    (method.penaltyParameterPos k hk hreached)

/-- Evaluating the bundled penalty of a reached positive stage at `x` gives the original
objective at `x` plus the stage weight times the kernel of the signed violation at `x`. -/
theorem stagePenaltyFunction_apply
    (method : Run n m) (k : ℕ) (hk : 1 ≤ k)
    (hreached : method.reached k) (x : EuclideanSpace ℝ (Fin n)) :
    (method.stagePenaltyFunction k hk hreached).toFun x =
      method.problem.objective x +
        method.penaltyParameter k * method.penaltyKernel (method.problem.constraintViolation x) := by
  exact @MixedPenalty.nonsmoothExact_apply n m method.problem method.penaltyKernel
    method.penaltyKernelStrong (method.penaltyParameter k)
    (method.penaltyParameterPos k hk hreached) x

/-- The `k`th stage terminates exactly when the selected stage-`k` subproblem solution is
feasible, equivalently when the signed violation vector vanishes. -/
def terminatedAt (method : Run n m) (k : ℕ) : Prop :=
  method.problem.constraintViolation (method.subproblemSolution k) = 0

/-- Unfolding `method.terminatedAt k` gives the stopping test
`method.problem.constraintViolation (x(σ_k)) = 0`. -/
theorem terminatedAt_iff
    (method : Run n m) (k : ℕ) :
    method.terminatedAt k ↔ method.problem.constraintViolation (method.subproblemSolution k) = 0 :=
  Iff.rfl

/-- For each reached stage `k ≥ 1`, the stage-`k` nonsmooth exact penalty subproblem is started
from the current iterate `x_k`. -/
theorem subproblemStartingPoint_eq_iterate
    (method : Run n m) {k : ℕ} (hk : 1 ≤ k)
    (hreached : method.reached k) :
    method.subproblemStartingPoint k = method.iterate k :=
  method.subproblemStartingPoint_spec k hk hreached

/-- At each reached positive stage, the selected solution globally minimizes that stage’s
nonsmooth exact penalty objective on `ℝ^n`. -/
theorem subproblemSolution_isMinimizer
    (method : Run n m) {k : ℕ} (hk : 1 ≤ k)
    (hreached : method.reached k) :
    IsMinOn
      (method.problem.nonsmoothExactPenalty
        method.penaltyKernel
        (method.penaltyParameter k))
      Set.univ
      (method.subproblemSolution k) :=
  method.subproblemSolution_spec k hk hreached

/-- The selected solution at a reached positive stage globally minimizes the evaluation of
that stage’s bundled exact penalty on the decision space. -/
theorem subproblemSolution_isMinimizer_stagePenaltyFunction
    (method : Run n m) {k : ℕ} (hk : 1 ≤ k)
    (hreached : method.reached k) :
    IsMinOn
      (method.stagePenaltyFunction k hk hreached).toFun
      Set.univ
      (method.subproblemSolution k) := by
  exact method.subproblemSolution_isMinimizer hk hreached

/-- If a positive stage `k` is reached, the run reaches stage `k + 1` exactly when the
stopping test `problem.constraintViolation (x(σ_k)) = 0` fails at stage `k`. -/
theorem reached_succ_iff_not_terminatedAt
    (method : Run n m) {k : ℕ} (hk : 1 ≤ k)
    (hreached : method.reached k) :
    method.reached (k + 1) ↔ ¬ method.terminatedAt k := by
  simpa [terminatedAt] using method.reached_succ_iff k hk hreached

/-- A reached successor of a positive stage forces that preceding stage to be reached. -/
theorem reached_of_reached_succ
    (method : Run n m) {k : ℕ} (hk : 1 ≤ k)
    (hreachedSucc : method.reached (k + 1)) :
    method.reached k := by
  -- Reachability forms a contiguous prefix, so a reached successor stage has a reached
  -- predecessor.
  exact method.reached_pred k hk hreachedSucc

/-- If a positive stage is not reached, its successor cannot be reached. -/
theorem not_reached_succ_of_not_reached
    (method : Run n m) {k : ℕ} (hk : 1 ≤ k)
    (hnotReached : ¬ method.reached k) :
    ¬ method.reached (k + 1) := by
  intro hreachedSucc
  -- A reached successor would force the current stage to be reached, contradicting `hnotReached`.
  exact hnotReached (method.reached_of_reached_succ hk hreachedSucc)

/-- Termination at a reached positive stage rules out reachability of its successor. -/
theorem not_reached_succ_of_terminatedAt
    (method : Run n m) {k : ℕ} (hk : 1 ≤ k)
    (hreached : method.reached k) (hterm : method.terminatedAt k) :
    ¬ method.reached (k + 1) := by
  intro hreachedSucc
  -- The successor-stage characterization turns a hypothetical next reached stage into the
  -- negation of the stage-`k` stopping test.
  exact ((method.reached_succ_iff_not_terminatedAt hk hreached).1 hreachedSucc) hterm

/-- If the run terminates at a reached positive stage `k`, then no later
stage `j > k` is reached. -/
theorem not_reached_of_terminatedAt
    (method : Run n m) {k j : ℕ} (hk : 1 ≤ k)
    (hreached : method.reached k) (hterm : method.terminatedAt k) (hkj : k < j) :
    ¬ method.reached j := by
  -- First show that every strict successor stage of `k` is unreachable once stage `k`
  -- terminates.
  have hgap : ∀ t : ℕ, ¬ method.reached (k + (t + 1)) := by
    intro t
    induction t with
    | zero =>
        -- The first later stage is ruled out directly by the stopping test at stage `k`.
        simpa using method.not_reached_succ_of_terminatedAt hk hreached hterm
    | succ t ih =>
        have hstage : 1 ≤ k + (t + 1) := by
          -- Every index of the form `k + (t + 1)` is a valid predecessor stage for
          -- `reached_pred`.
          simpa [Nat.add_assoc] using Nat.succ_le_succ (Nat.zero_le (k + t))
        -- Once stage `k + (t + 1)` is known unreachable, the predecessor-closure of `reached`
        -- forbids the next stage as well.
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          (method.not_reached_succ_of_not_reached hstage ih)
  have hkSuccLe : k + 1 ≤ j := Nat.succ_le_of_lt hkj
  let t := j - (k + 1)
  have hj : j = k + (t + 1) := by
    -- Normalize any later index `j` to a successor gap over `k`.
    calc
      j = (k + 1) + (j - (k + 1)) := (Nat.add_sub_of_le hkSuccLe).symm
      _ = k + (t + 1) := by
        simp [t, Nat.add_assoc, Nat.add_comm]
  -- The normalized gap now falls under the uniform induction statement `hgap`.
  rw [hj]
  exact hgap t

/-- If a reached positive stage `k` does not terminate, then the next iterate is updated to the selected
stage-`k` exact-penalty minimizer `x(σ_k)`. -/
theorem iterate_update_eq
    (method : Run n m) {k : ℕ} (hk : 1 ≤ k)
    (hreached : method.reached k) (hactive : ¬ method.terminatedAt k) :
    method.iterate (k + 1) = method.subproblemSolution k := by
  rcases method.stop_or_step k hk hreached with hterm | hstep
  · exact (False.elim <| hactive hterm)
  · exact hstep.1

/-- If a reached positive stage `k` does not terminate, then the next penalty parameter is multiplied by
`10`, so `σ_(k+1) = 10 * σ_k`. -/
theorem penaltyParameter_update_eq
    (method : Run n m) {k : ℕ} (hk : 1 ≤ k)
    (hreached : method.reached k) (hactive : ¬ method.terminatedAt k) :
    method.penaltyParameter (k + 1) = 10 * method.penaltyParameter k := by
  rcases method.stop_or_step k hk hreached with hterm | hstep
  · exact (False.elim <| hactive hterm)
  · exact hstep.2

end Run

end ReasLib.Optimization.Constraints.ExactPenalty

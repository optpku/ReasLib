/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.Newton.MatrixStep
public import ReasLib.Optimization.Constraints.InteriorPoint
public import ReasLib.Optimization.Constraints.InteriorPoint.LogBarrier

/-!
# An inexact logarithmic barrier method

A stage records a strictly feasible iterate, a positive penalty parameter,
and a Newton direction for the logarithmic barrier objective. A moving step
takes the full direction if all updated slacks are positive. Otherwise the
step length is nine tenths of the greatest weakly feasible trial length on
the unit interval, where a slack vanishes.

A stationary stage tests the objective gradient norm. A moving stage tests
the scaled barrier sum at the updated iterate. A continuation multiplies
the penalty parameter by ten and requires a valid next state.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 10.3.
-/

public section

noncomputable section

open scoped Gradient

variable {n m : ℕ}

namespace InexactLogBarrier

/-- The feasible steplengths along the trial ray `x + β • d` are the `β ∈ [0, 1]`
for which every inequality constraint remains weakly feasible. -/
@[expose] def feasibleStepSet
    (constraint : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (x d : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  {β | β ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ i : Fin m, 0 ≤ constraint i (x + β • d)}

/-- The steplength rule accepts `α = 1` if all slacks at `x + d` are positive. Otherwise
it takes the greatest weakly feasible `ᾱ ∈ (0, 1]` on the trial ray with a zero slack at
`x + ᾱ • d`, and sets `α = (9 / 10) * ᾱ`. -/
inductive StepSizeCase
    (constraint : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) (α : ℝ) : Prop where
  | fullStep
      (h_eq : α = 1)
      (h_strictInterior : ∀ i : Fin m, 0 < constraint i (x + d)) :
      StepSizeCase constraint x d α
  | boundaryStep
      (alphaBar : ℝ)
      (h_not_strictInterior : ¬ ∀ i : Fin m, 0 < constraint i (x + d))
      (h_mem : alphaBar ∈ Set.Ioc (0 : ℝ) 1)
      (h_isGreatest : IsGreatest (feasibleStepSet constraint x d) alphaBar)
      (h_boundary : ∃ i : Fin m, constraint i (x + alphaBar • d) = 0)
      (h_eq : α = (9 / 10 : ℝ) * alphaBar) :
      StepSizeCase constraint x d α

/-- A log-barrier stage state records the current iterate `x`, penalty parameter `σ`,
and candidate Newton direction `d` at `(x, σ)`. -/
structure StageState (n m : ℕ) where
  iterate : EuclideanSpace ℝ (Fin n)
  penaltyParameter : ℝ
  direction : EuclideanSpace ℝ (Fin n)

namespace StageState

/-- The iterate update at `state` with steplength `α` is `x + α • d`. -/
@[expose] def nextIterate (state : StageState n m) (α : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  state.iterate + α • state.direction

/-- Evaluating `state.nextIterate α` gives its iterate plus `α` times its direction. -/
theorem nextIterate_eq
    (state : StageState n m) (α : ℝ) :
    state.nextIterate α = state.iterate + α • state.direction :=
  rfl

end StageState

end InexactLogBarrier

/-- An inexact log-barrier method records an objective `f`, inequality constraints `cᵢ`,
their Hessian matrix fields, and a nonnegative tolerance. Its initial state has strictly
positive slacks and penalty parameter, a nonsingular Newton matrix, and the direction
given by the log-barrier Newton formula. Valid states satisfy those same four requirements.
The steplength rule governs moving states, and a stationary penalty increase keeps the
iterate and stage index while multiplying the penalty parameter by ten. -/
structure InexactLogBarrier (n m : ℕ) where
  objective : EuclideanSpace ℝ (Fin n) → ℝ
  constraint : Fin m → EuclideanSpace ℝ (Fin n) → ℝ
  objectiveHessian : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ
  constraintHessian :
    Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ
  objective_hessian : Newton.IsHessianMatrixField objective objectiveHessian
  constraint_hessian : ∀ i : Fin m, Newton.IsHessianMatrixField (constraint i) (constraintHessian i)
  tolerance : ℝ
  toleranceNonneg : 0 ≤ tolerance
  initialState : InexactLogBarrier.StageState n m
  /-- Every inequality slack `cᵢ(x₁)` is positive at the initial iterate `x₁`. -/
  initialState_strictFeasible :
    ∀ i : Fin m, 0 < constraint i initialState.iterate
  initialPenaltyParameterPos : 0 < initialState.penaltyParameter
  initialNewtonMatrix_nonsingular :
    LogBarrier.NewtonMatrixNonsingular
      constraint
      objectiveHessian
      constraintHessian
      initialState.penaltyParameter
      initialState.iterate
  initialDirection_eq :
    initialState.direction =
      LogBarrier.direction
        objective
        constraint
        objectiveHessian
        constraintHessian
        initialState.penaltyParameter
        initialState.iterate

namespace InexactLogBarrier

/-- Forgetting the Newton data gives an interior-point penalty problem with the fixed
logarithmic barrier `c ↦ log (1 / c)` and the initial iterate witnessing strict feasibility. -/
@[expose] def toInteriorPointPenaltyProblem
    (method : InexactLogBarrier n m) :
    InteriorPointPenaltyProblem (EuclideanSpace ℝ (Fin n)) (Fin m) where
  objective := method.objective
  constraint := method.constraint
  strictFeasibleSet_nonempty := ⟨method.initialState.iterate, method.initialState_strictFeasible⟩
  barrier := fun c ↦ Real.log (1 / c)
  barrier_large_near_zero := LogBarrier.largeNearZero
  barrier_antitone := by
    intro c₁ c₂ hc₁ h
    exact LogBarrier.antitone hc₁ h

/-- The recorded initial iterate belongs to the strict feasible set. -/
theorem initialPoint_mem_strictFeasibleSet
    (method : InexactLogBarrier n m) :
    method.initialState.iterate ∈ method.toInteriorPointPenaltyProblem.strictFeasibleSet := by
  -- Rewrite strict-feasible membership and unfold the owner projection to recover the stored
  -- pointwise positivity condition on `method.constraint`.
  simpa [toInteriorPointPenaltyProblem, InteriorPointPenaltyProblem.mem_strictFeasibleSet_iff] using
    method.initialState_strictFeasible

/-- A valid stage state is strictly feasible, has a positive penalty parameter and a
nonsingular Newton matrix, and records the log-barrier Newton direction. -/
@[expose] def IsStageState
    (method : InexactLogBarrier n m)
    (state : StageState n m) : Prop :=
  state.iterate ∈ method.toInteriorPointPenaltyProblem.strictFeasibleSet ∧
    0 < state.penaltyParameter ∧
    LogBarrier.NewtonMatrixNonsingular
      method.constraint
      method.objectiveHessian
      method.constraintHessian
      state.penaltyParameter
      state.iterate ∧
    state.direction =
      LogBarrier.direction
        method.objective
        method.constraint
        method.objectiveHessian
        method.constraintHessian
        state.penaltyParameter
        state.iterate

/-- Stage validity is equivalent to strict feasibility, positivity of the penalty parameter,
nonsingularity of the Newton matrix, and the log-barrier direction equation. -/
theorem isStageState_iff
    (method : InexactLogBarrier n m)
    (state : StageState n m) :
    method.IsStageState state ↔
      state.iterate ∈ method.toInteriorPointPenaltyProblem.strictFeasibleSet ∧
        0 < state.penaltyParameter ∧
        LogBarrier.NewtonMatrixNonsingular
          method.constraint
          method.objectiveHessian
          method.constraintHessian
          state.penaltyParameter
          state.iterate ∧
        state.direction =
          LogBarrier.direction
            method.objective
            method.constraint
            method.objectiveHessian
            method.constraintHessian
            state.penaltyParameter
            state.iterate := by
  -- This theorem is the direct definitional expansion of `IsStageState`.
  rfl

/-- The recorded initial state satisfies all four stage validity conditions. -/
theorem initialState_isStageState
    (method : InexactLogBarrier n m) :
    method.IsStageState method.initialState := by
  -- Assemble the four validity conditions from the recorded initial-state fields.
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact method.initialPoint_mem_strictFeasibleSet
  · exact method.initialPenaltyParameterPos
  · exact method.initialNewtonMatrix_nonsingular
  · exact method.initialDirection_eq

/-- The log-barrier Newton matrix at the initial iterate and penalty parameter is nonsingular. -/
theorem initialNewtonMatrix_nonsingularAt
    (method : InexactLogBarrier n m) :
    LogBarrier.NewtonMatrixNonsingular
      method.constraint
      method.objectiveHessian
      method.constraintHessian
      method.initialState.penaltyParameter
      method.initialState.iterate := by
  -- Project the stored nonsingularity assumption from the method data.
  simpa using method.initialNewtonMatrix_nonsingular

/-- The recorded initial direction equals the log-barrier Newton direction at the initial state. -/
theorem initialDirection_eq_formula
    (method : InexactLogBarrier n m) :
    method.initialState.direction =
      LogBarrier.direction
        method.objective
        method.constraint
        method.objectiveHessian
        method.constraintHessian
        method.initialState.penaltyParameter
        method.initialState.iterate := by
  -- Project the stored initial direction formula from the method data.
  simpa using method.initialDirection_eq

/-- The steplength rule requires a nonzero direction and either the full-step or the
boundary-step case of the log-barrier line search. -/
@[expose] def StepSizeSpec
    (method : InexactLogBarrier n m)
    (state : StageState n m) (α : ℝ) : Prop :=
  state.direction ≠ 0 ∧
    StepSizeCase method.constraint state.iterate state.direction α

/-- The steplength specification is equivalent to a nonzero direction and the steplength case. -/
theorem stepSizeSpec_iff
    (method : InexactLogBarrier n m)
    (state : StageState n m) (α : ℝ) :
    method.StepSizeSpec state α ↔
      state.direction ≠ 0 ∧
        StepSizeCase method.constraint state.iterate state.direction α := by
  -- This theorem is the direct definitional expansion of `StepSizeSpec`.
  rfl

/-- The moving stopping test compares the barrier sum at the updated iterate `x + α • d`,
scaled by the reciprocal of the current penalty parameter, with the tolerance. -/
@[expose] def terminatedAtNextIterate
    (method : InexactLogBarrier n m)
    (state : StageState n m) (α : ℝ) : Prop :=
  (1 / state.penaltyParameter) *
      method.toInteriorPointPenaltyProblem.barrierSum (state.nextIterate α) ≤
    method.tolerance

/-- The moving stopping test holds exactly when the scaled barrier sum at the updated iterate
is at most the tolerance. -/
theorem terminatedAtNextIterate_iff
    (method : InexactLogBarrier n m)
    (state : StageState n m) (α : ℝ) :
    method.terminatedAtNextIterate state α ↔
      (1 / state.penaltyParameter) *
          method.toInteriorPointPenaltyProblem.barrierSum (state.nextIterate α) ≤
        method.tolerance :=
  Iff.rfl

/-- Processing a stage yields a stationary stop, a stationary penalty increase with
a recomputed state at the same stage, a moving stop with the new iterate, or a moving
penalty increase with the state at the next stage. -/
inductive TransitionResult (n m : ℕ) where
  | stationaryStop
  | stationaryIncreasePenalty (nextState : StageState n m)
  | movingStop (stepSize : ℝ) (nextIterate : EuclideanSpace ℝ (Fin n))
  | movingIncreasePenalty
      (stepSize : ℝ) (nextState : StageState n m)

namespace TransitionResult

/-- A result is terminating in the stationary gradient-test branch or the moving
barrier-budget branch. -/
@[expose] def terminates (result : TransitionResult n m) : Prop :=
  match result with
  | .stationaryStop => True
  | .stationaryIncreasePenalty _ => False
  | .movingStop _ _ => True
  | .movingIncreasePenalty _ _ => False

/-- A result terminates exactly when it is a stationary stop or a moving stop. -/
theorem terminates_iff
    (result : TransitionResult n m) :
    result.terminates ↔
      result = .stationaryStop ∨ ∃ α x', result = .movingStop α x' := by
  -- Separate the four constructors; each branch is decided by the definition of `terminates`.
  cases result <;> simp [terminates]

end TransitionResult

/-- A log-barrier transition starts at a valid state of a stage `k ≥ 1`.
For a zero direction, it stops if the objective gradient norm is at most the tolerance.
Otherwise it stays at stage `k` and recomputes a valid state at the same iterate with ten times
the penalty parameter. For a nonzero direction it applies the steplength rule, advances to
stage `k + 1`, and stops at the updated iterate if the barrier budget test holds. If the test
fails it records a valid state at the updated iterate with ten times the penalty parameter. -/
inductive Transition
    (method : InexactLogBarrier n m)
    (k : ℕ) (state : StageState n m) :
    ℕ → TransitionResult n m → Prop where
  | stationaryStop
      (hk : 1 ≤ k)
      (h_state : method.IsStageState state)
      (h_direction : state.direction = 0)
      (h_gradient :
        ‖∇ method.objective state.iterate‖ ≤ method.tolerance) :
      Transition method k state k TransitionResult.stationaryStop
  | stationaryIncreasePenalty
      (hk : 1 ≤ k)
      (h_state : method.IsStageState state)
      (h_direction : state.direction = 0)
      (h_not_gradient :
        ¬ (‖∇ method.objective state.iterate‖ ≤ method.tolerance))
      (nextState : StageState n m)
      (h_iterate : nextState.iterate = state.iterate)
      (h_penalty : nextState.penaltyParameter = 10 * state.penaltyParameter)
      (h_nextState : method.IsStageState nextState) :
      Transition method k state k
        (TransitionResult.stationaryIncreasePenalty nextState)
  | movingStop
      (hk : 1 ≤ k)
      (h_state : method.IsStageState state)
      (α : ℝ)
      (h_stepSize : method.StepSizeSpec state α)
      (h_budget : method.terminatedAtNextIterate state α) :
      Transition method k state (k + 1)
        (TransitionResult.movingStop α (state.nextIterate α))
  | movingIncreasePenalty
      (hk : 1 ≤ k)
      (h_state : method.IsStageState state)
      (α : ℝ)
      (h_stepSize : method.StepSizeSpec state α)
      (h_not_budget : ¬ method.terminatedAtNextIterate state α)
      (nextState : StageState n m)
      (h_iterate : nextState.iterate = state.nextIterate α)
      (h_penalty : nextState.penaltyParameter = 10 * state.penaltyParameter)
      (h_nextState : method.IsStageState nextState) :
      Transition method k state (k + 1)
        (TransitionResult.movingIncreasePenalty α nextState)

end InexactLogBarrier

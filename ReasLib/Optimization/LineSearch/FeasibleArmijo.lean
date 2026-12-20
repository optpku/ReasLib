/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.WithBot
public import ReasLib.Optimization.LineSearch.FeasibleStep

/-!
# Feasible-direction Armijo search

The search starts at step length one with an infinite upper bound. An
accepted trial doubles the step while the bound is infinite and ends the
search once the bound is finite. A rejected trial becomes the new upper
bound, and the next trial uses half its step length.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 11.
-/

public section

namespace LineSearch.FeasibleArmijo

variable {n : ℕ}

/-- The state of a feasible-direction Armijo search records a real trial steplength and an
upper bound that may be infinite. -/
structure State where
  upper : WithTop ℝ
  trial : ℝ

/-- A feasible-direction Armijo search starts with trial steplength `1` and upper bound `⊤`. -/
@[expose] def State.initial : State where
  upper := ⊤
  trial := 1

/-- The initial upper bound is `⊤` and the initial trial steplength is `1`. -/
theorem State.initial_eq :
    State.initial =
      { upper := (⊤ : WithTop ℝ)
        trial := 1 } :=
  rfl

/-- A feasible-direction Armijo transition returns an accepted steplength or the next search state. -/
inductive StepResult where
  | stop (acceptedStep : ℝ)
  | continueWith (nextState : State)

/-- A feasible-direction Armijo transition stops at an accepted trial when the upper bound is
finite. With upper bound `⊤`, it doubles an accepted trial and keeps the bound infinite. On
rejection, it sets the upper bound to the current trial and halves the trial steplength. -/
@[expose] noncomputable def step
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (c1 : ℝ) (x d : EuclideanSpace ℝ (Fin n)) (state : State) :
    StepResult :=
  let _ : Decidable (_root_.feasiblePointArmijoAccepts f X c1 x d state.trial) :=
    Classical.decPred (fun α ↦ _root_.feasiblePointArmijoAccepts f X c1 x d α) state.trial
  if _root_.feasiblePointArmijoAccepts f X c1 x d state.trial then
    WithTop.recTopCoe (C := fun _ => StepResult)
      (.continueWith
        { upper := ⊤
          trial := 2 * state.trial })
      (fun _ => .stop state.trial)
      state.upper
  else
    .continueWith
      { upper := state.trial
        trial := state.trial / 2 }

/-- The transition stops at the current trial exactly when the feasible-point Armijo test
accepts the trial and the upper bound is finite. -/
theorem step_eq_stop_iff
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {c1 : ℝ} {x d : EuclideanSpace ℝ (Fin n)} {state : State} :
    step f X c1 x d state = .stop state.trial ↔
      _root_.feasiblePointArmijoAccepts f X c1 x d state.trial ∧
        ∃ αMax : ℝ, state.upper = αMax := by
  classical
  constructor
  · intro hStep
    by_cases hAccept : _root_.feasiblePointArmijoAccepts f X c1 x d state.trial
    · cases hUpper : state.upper using WithTop.recTopCoe with
      | top =>
          simp [step, hAccept, hUpper] at hStep
      | coe αMax =>
          exact ⟨hAccept, ⟨αMax, rfl⟩⟩
    · simp [step, hAccept] at hStep
  · rintro ⟨hAccept, αMax, hUpper⟩
    simp [step, hAccept, hUpper]

/-- The transition doubles the trial and keeps the upper bound infinite exactly when the
feasible-point Armijo test accepts the trial and the current upper bound is infinite. -/
theorem step_eq_expand_iff
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {c1 : ℝ} {x d : EuclideanSpace ℝ (Fin n)} {state : State} :
    step f X c1 x d state =
      StepResult.continueWith
        { upper := (⊤ : WithTop ℝ)
          trial := 2 * state.trial } ↔
      _root_.feasiblePointArmijoAccepts f X c1 x d state.trial ∧
        state.upper = ⊤ := by
  classical
  constructor
  · intro hStep
    by_cases hAccept : _root_.feasiblePointArmijoAccepts f X c1 x d state.trial
    · cases hUpper : state.upper using WithTop.recTopCoe with
      | top =>
          exact ⟨hAccept, rfl⟩
      | coe αMax =>
          simp [step, hAccept, hUpper] at hStep
    · simp [step, hAccept] at hStep
  · rintro ⟨hAccept, hUpper⟩
    simp [step, hAccept, hUpper]

/-- The transition sets the upper bound to the current trial and halves the trial exactly when
the feasible-point Armijo test rejects it. -/
theorem step_eq_shrink_iff
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {c1 : ℝ} {x d : EuclideanSpace ℝ (Fin n)} {state : State} :
    step f X c1 x d state =
      StepResult.continueWith
        { upper := (state.trial : WithTop ℝ)
          trial := state.trial / 2 } ↔
      ¬ _root_.feasiblePointArmijoAccepts f X c1 x d state.trial := by
  classical
  constructor
  · intro hStep
    by_cases hAccept : _root_.feasiblePointArmijoAccepts f X c1 x d state.trial
    · cases hUpper : state.upper using WithTop.recTopCoe with
      | top =>
          simp [step, hAccept, hUpper] at hStep
      | coe αMax =>
          simp [step, hAccept, hUpper] at hStep
    · exact hAccept
  · intro hReject
    simp [step, hReject]

/-- The feasible-direction Armijo transition expands an accepted trial with infinite upper bound,
stops at an accepted trial with finite upper bound, and halves a rejected trial while setting
the upper bound to that trial. Each outcome characterizes its corresponding test and bound conditions. -/
theorem step_spec
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (c1 : ℝ) (x d : EuclideanSpace ℝ (Fin n)) (state : State) :
    (step f X c1 x d state =
        StepResult.continueWith
          { upper := (⊤ : WithTop ℝ)
            trial := 2 * state.trial } ↔
      _root_.feasiblePointArmijoAccepts f X c1 x d state.trial ∧ state.upper = ⊤) ∧
      (step f X c1 x d state = .stop state.trial ↔
        _root_.feasiblePointArmijoAccepts f X c1 x d state.trial ∧
          ∃ αMax : ℝ, state.upper = αMax) ∧
      (step f X c1 x d state =
          StepResult.continueWith
            { upper := (state.trial : WithTop ℝ)
              trial := state.trial / 2 } ↔
        ¬ _root_.feasiblePointArmijoAccepts f X c1 x d state.trial) := by
  refine ⟨step_eq_expand_iff, ?_⟩
  exact ⟨step_eq_stop_iff,
    step_eq_shrink_iff⟩

end LineSearch.FeasibleArmijo

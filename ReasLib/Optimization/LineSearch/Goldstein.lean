/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.WithBot

/-!
# Goldstein line search

The Goldstein rule bounds the objective change on a line above and below by
multiples of the initial linear prediction. The search bisects a finite bracket
after a rejected trial. When the lower Goldstein inequality fails and there is
no finite upper endpoint, the search increases the trial by a multiplicative
factor. A finite run ends at a trial satisfying both inequalities.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 2.
-/

public section

/-- The lower endpoint, upper endpoint, trial step, and iteration of Goldstein line search.
The upper endpoint is a finite real bound or `⊤` for an unbounded bracket. -/
structure GoldsteinLineSearchState where
  lower : ℝ
  upper : WithTop ℝ
  trial : ℝ
  iteration : ℕ

/-- The admissible Goldstein parameter satisfies `0 < ρ < 1 / 2`. -/
@[expose] def GoldsteinParameters (ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ < 1 / 2

/-- Expanding `GoldsteinParameters` gives the parameter bounds `0 < ρ < 1 / 2`. -/
theorem goldsteinParameters_iff {ρ : ℝ} :
    GoldsteinParameters ρ ↔ 0 < ρ ∧ ρ < 1 / 2 :=
  Iff.rfl

/-- The Armijo-type upper bound `φ α ≤ φ 0 + ρ * α * φPrime0` for a Goldstein trial step. -/
@[expose] def goldsteinSufficientDecrease
    (φ : ℝ → ℝ) (φPrime0 ρ α : ℝ) : Prop :=
  φ α ≤ φ 0 + ρ * α * φPrime0

/-- The lower Goldstein bound `φ 0 + (1 - ρ) * α * φPrime0 ≤ φ α` for a trial step. -/
@[expose] def goldsteinLowerInequality
    (φ : ℝ → ℝ) (φPrime0 ρ α : ℝ) : Prop :=
  φ 0 + (1 - ρ) * α * φPrime0 ≤ φ α

/-- The Goldstein acceptance condition combines sufficient decrease and the lower Goldstein bound. -/
@[expose] def goldsteinCondition
    (φ : ℝ → ℝ) (φPrime0 ρ α : ℝ) : Prop :=
  goldsteinSufficientDecrease φ φPrime0 ρ α ∧
    goldsteinLowerInequality φ φPrime0 ρ α

namespace LineSearch.Goldstein

/-- A steplength `α` is acceptable for Goldstein line search on the real profile `φ`
with stored slope datum `φPrime0` if `0 < ρ < 1 / 2`, `0 < α`, and both bounds
`φ α ≤ φ 0 + ρ * α * φPrime0` and `φ 0 + (1 - ρ) * α * φPrime0 ≤ φ α` hold. -/
@[expose] def IsAcceptable (φ : ℝ → ℝ) (φPrime0 ρ α : ℝ) : Prop :=
  GoldsteinParameters ρ ∧ 0 < α ∧ goldsteinCondition φ φPrime0 ρ α

/-- Goldstein acceptance implies that the coefficient `ρ` satisfies `0 < ρ < 1 / 2`. -/
theorem IsAcceptable.parameters {φ : ℝ → ℝ} {φPrime0 ρ α : ℝ}
    (h : IsAcceptable φ φPrime0 ρ α) : GoldsteinParameters ρ :=
  h.1

/-- A Goldstein-acceptable steplength is strictly positive. -/
theorem IsAcceptable.step_pos {φ : ℝ → ℝ} {φPrime0 ρ α : ℝ}
    (h : IsAcceptable φ φPrime0 ρ α) : 0 < α :=
  h.2.1

/-- Goldstein acceptance implies both Goldstein inequalities evaluated at the stored slope
datum `φPrime0`. -/
theorem IsAcceptable.core {φ : ℝ → ℝ} {φPrime0 ρ α : ℝ}
    (h : IsAcceptable φ φPrime0 ρ α) : goldsteinCondition φ φPrime0 ρ α :=
  h.2.2

/-- Goldstein acceptance is equivalent to admissible coefficient bounds, a positive steplength,
and the two Goldstein inequalities for the stored slope datum. -/
theorem IsAcceptable.iff {φ : ℝ → ℝ} {φPrime0 ρ α : ℝ} :
    IsAcceptable φ φPrime0 ρ α ↔
      GoldsteinParameters ρ ∧
        0 < α ∧
        φ α ≤ φ 0 + ρ * α * φPrime0 ∧
        φ 0 + (1 - ρ) * α * φPrime0 ≤ φ α :=
  Iff.rfl

/-- The set of steplengths satisfying the Goldstein rule for the profile `φ`, stored slope
datum `φPrime0`, and coefficient `ρ`. -/
@[expose] def acceptableSteps (φ : ℝ → ℝ) (φPrime0 ρ : ℝ) : Set ℝ :=
  {α | IsAcceptable φ φPrime0 ρ α}

/-- A steplength belongs to `acceptableSteps` exactly when it satisfies the Goldstein rule. -/
theorem mem_acceptableSteps {φ : ℝ → ℝ} {φPrime0 ρ α : ℝ} :
    α ∈ acceptableSteps φ φPrime0 ρ ↔ IsAcceptable φ φPrime0 ρ α :=
  Iff.rfl

end LineSearch.Goldstein

/-- The initial trial step must be at most the initial upper endpoint in `WithTop ℝ`.
An upper endpoint of `⊤` allows every real trial step. -/
@[expose] def goldsteinInitialWithinUpperBound
    (α0 : ℝ) (upper0 : WithTop ℝ) : Prop :=
  (α0 : WithTop ℝ) ≤ upper0

/-- The initial Goldstein state is `(0, upper0, α0, 0)`. -/
@[expose]
def GoldsteinLineSearchState.initial
    (α0 : ℝ) (upper0 : WithTop ℝ) : GoldsteinLineSearchState where
  lower := 0
  upper := upper0
  trial := α0
  iteration := 0

/-- One iteration of Goldstein line search either stops with an accepted step or produces the
next algorithmic state. -/
inductive GoldsteinLineSearchStepResult where
  | stop (acceptedStep : ℝ)
  | continueWith (nextState : GoldsteinLineSearchState)

/-- A Goldstein transition tests sufficient decrease first. If it fails, the transition sets
the upper endpoint to the trial and bisects the resulting bracket. If both Goldstein
inequalities hold, it accepts the trial. Otherwise it sets the lower endpoint to the trial
and bisects against a finite upper endpoint or expands to `t * state.trial` when the upper
endpoint is `⊤`. Every continuation increments the iteration. -/
@[expose] noncomputable def goldsteinLineSearchStep
    (φ : ℝ → ℝ) (φPrime0 ρ t : ℝ) (state : GoldsteinLineSearchState) :
    GoldsteinLineSearchStepResult :=
  if φ state.trial ≤ φ 0 + ρ * state.trial * φPrime0 then
    if φ 0 + (1 - ρ) * state.trial * φPrime0 ≤ φ state.trial then
      .stop state.trial
    else
      WithTop.recTopCoe (C := fun _ => GoldsteinLineSearchStepResult)
        (.continueWith
          { lower := state.trial
            upper := ⊤
            trial := t * state.trial
            iteration := state.iteration + 1 })
        (fun (b : ℝ) =>
          .continueWith
            { lower := state.trial
              upper := b
              trial := (state.trial + b) / 2
              iteration := state.iteration + 1 })
        state.upper
  else
    .continueWith
      { lower := state.lower
        upper := state.trial
        trial := (state.lower + state.trial) / 2
        iteration := state.iteration + 1 }

/-- `goldsteinLineSearchStep` stops exactly when the current trial step satisfies both
Goldstein inequalities. -/
theorem goldsteinLineSearchStep_eq_stop_iff
    {φ : ℝ → ℝ} {φPrime0 ρ t : ℝ} {state : GoldsteinLineSearchState} :
    goldsteinLineSearchStep φ φPrime0 ρ t state = .stop state.trial ↔
      goldsteinCondition φ φPrime0 ρ state.trial := by
  -- Split on the Step 2 sufficient-decrease test.
  by_cases hDecrease : φ state.trial ≤ φ 0 + ρ * state.trial * φPrime0
  · -- Under sufficient decrease, split on the Step 3 lower Goldstein inequality.
    by_cases hLower : φ 0 + (1 - ρ) * state.trial * φPrime0 ≤ φ state.trial
    · -- If both inequalities hold, the algorithm stops exactly at the current trial step.
      simp [goldsteinLineSearchStep, goldsteinCondition, goldsteinSufficientDecrease,
        goldsteinLowerInequality, hDecrease, hLower]
    · -- If the lower inequality fails, every branch continues with a new state.
      cases hUpper : state.upper using WithTop.recTopCoe <;>
        simp [goldsteinLineSearchStep, goldsteinCondition, goldsteinSufficientDecrease,
          goldsteinLowerInequality, hDecrease, hLower, hUpper]
  · -- If sufficient decrease already fails, the step cannot stop.
    simp [goldsteinLineSearchStep, goldsteinCondition, goldsteinSufficientDecrease,
      goldsteinLowerInequality, hDecrease]

/-- Goldstein line-search inputs for a one-dimensional profile `φ` with derivative
`φPrime0` at zero, coefficient `0 < ρ < 1 / 2`, and expansion factor `1 < t`.

The initial lower endpoint is zero, and the trial `α0` is nonnegative and at most
`upper0 : WithTop ℝ`. For a finite upper endpoint this is the usual real upper bound on
`α0`. The transition `GoldsteinLineSearch.step` uses the stored slope, coefficient,
and expansion factor. -/
structure GoldsteinLineSearch (φ : ℝ → ℝ) where
  φPrime0 : ℝ
  hasDerivAt_zero : HasDerivAt φ φPrime0 0
  ρ : ℝ
  t : ℝ
  α0 : ℝ
  upper0 : WithTop ℝ
  parameters : GoldsteinParameters ρ
  expansion_gt_one : 1 < t
  initial_nonneg : 0 ≤ α0
  initial_within_upper : goldsteinInitialWithinUpperBound α0 upper0

/-- Replace the initial trial and upper endpoint of a Goldstein search given that the new trial
is nonnegative and at most the new upper endpoint in `WithTop ℝ`. -/
def GoldsteinLineSearch.withInitialBracket
    {φ : ℝ → ℝ} (search : GoldsteinLineSearch φ) (α0 : ℝ) (upper0 : WithTop ℝ)
    (initial_nonneg : 0 ≤ α0)
    (initial_within_upper : goldsteinInitialWithinUpperBound α0 upper0) :
    GoldsteinLineSearch φ :=
  { search with
    α0 := α0
    upper0 := upper0
    initial_nonneg := initial_nonneg
    initial_within_upper := initial_within_upper }

/-- The `ρ` stored in a Goldstein line-search datum satisfies the textbook Goldstein
parameter bounds. -/
theorem GoldsteinLineSearch.parameters_iff
    {φ : ℝ → ℝ} (search : GoldsteinLineSearch φ) :
    0 < search.ρ ∧ search.ρ < (1 / 2 : ℝ) := by
  exact goldsteinParameters_iff.mp search.parameters

/-- Initialize the bracket, trial, and iteration from certified Goldstein line-search inputs. -/
@[expose] def GoldsteinLineSearch.initialState
    {φ : ℝ → ℝ} (search : GoldsteinLineSearch φ) : GoldsteinLineSearchState :=
  GoldsteinLineSearchState.initial search.α0 search.upper0

/-- Perform one transition using the profile and scalar parameters of a Goldstein search. -/
@[expose] noncomputable def GoldsteinLineSearch.step
    {φ : ℝ → ℝ} (search : GoldsteinLineSearch φ) (state : GoldsteinLineSearchState) :
    GoldsteinLineSearchStepResult :=
  goldsteinLineSearchStep φ search.φPrime0 search.ρ search.t state

/-- The state transition function determined by a Goldstein line-search input. -/
@[expose] noncomputable def GoldsteinLineSearch.transition
    {φ : ℝ → ℝ} (search : GoldsteinLineSearch φ) :
    GoldsteinLineSearchState → GoldsteinLineSearchStepResult :=
  search.step

/-- The transition function evaluated at a state performs the Goldstein step at that state. -/
theorem GoldsteinLineSearch.transition_apply
    {φ : ℝ → ℝ} (search : GoldsteinLineSearch φ) (state : GoldsteinLineSearchState) :
    search.transition state = search.step state :=
  rfl

/-- A terminating execution trace of Goldstein line search for a one-dimensional model `φ`.

The run extends the input `GoldsteinLineSearch φ`, so the initial state
`a₀ = 0`, `b₀ = upper₀ : WithTop ℝ`, `α₀`, `k = 0`, the parameter bounds `0 < ρ < 1 / 2`,
the expansion factor `t > 1`, and the derivative witness `HasDerivAt φ φPrime0 0`
are inherited directly from the underlying search datum. For each nonterminal index `j`,
the next state is produced by the inherited transition map `GoldsteinLineSearch.step`.
The run stops at the first index `terminalIndex` where the current trial step satisfies
the Goldstein rule and is therefore accepted. -/
structure GoldsteinLineSearchRun (φ : ℝ → ℝ) extends GoldsteinLineSearch φ where
  terminalIndex : ℕ
  state : ℕ → GoldsteinLineSearchState
  state_zero : state 0 = toGoldsteinLineSearch.initialState
  step_continue :
    ∀ j : ℕ, j < terminalIndex →
      toGoldsteinLineSearch.step (state j) = .continueWith (state (j + 1))
  terminal_stop :
    toGoldsteinLineSearch.step (state terminalIndex) = .stop (state terminalIndex).trial

/-- If the first Goldstein transition accepts the initial trial, the run has terminal index zero
and can record the initial state at every index. -/
def GoldsteinLineSearchRun.ofInitialStop
    {φ : ℝ → ℝ} (search : GoldsteinLineSearch φ)
    (hStop : search.step search.initialState = .stop search.initialState.trial) :
    GoldsteinLineSearchRun φ where
  toGoldsteinLineSearch := search
  terminalIndex := 0
  state := fun _ => search.initialState
  state_zero := rfl
  step_continue := fun j hj => (Nat.not_lt_zero j hj).elim
  terminal_stop := hStop

/-- The recorded state sequence `k ↦ (a_k, b_k, α_k, k)` of a Goldstein run. -/
@[expose] def GoldsteinLineSearchRun.stateSequence
    {φ : ℝ → ℝ} (run : GoldsteinLineSearchRun φ) : ℕ → GoldsteinLineSearchState :=
  run.state

/-- Evaluating the state sequence of a Goldstein run at `k` returns its recorded state at `k`. -/
theorem GoldsteinLineSearchRun.stateSequence_apply
    {φ : ℝ → ℝ} (run : GoldsteinLineSearchRun φ) (k : ℕ) :
    run.stateSequence k = run.state k :=
  rfl

/-- The `ρ` stored in a Goldstein line-search run satisfies the textbook Goldstein
parameter bounds. -/
theorem GoldsteinLineSearchRun.parameters_iff
    {φ : ℝ → ℝ} (run : GoldsteinLineSearchRun φ) :
    0 < run.ρ ∧ run.ρ < (1 / 2 : ℝ) := by
  exact run.toGoldsteinLineSearch.parameters_iff

/-- The accepted terminal trial of a recorded Goldstein line-search run satisfies both
Goldstein inequalities. -/
theorem GoldsteinLineSearchRun.terminal_goldsteinCondition
    {φ : ℝ → ℝ} (run : GoldsteinLineSearchRun φ) :
    goldsteinCondition φ run.φPrime0 run.ρ (run.state run.terminalIndex).trial := by
  -- Rewrite the terminal stop witness into the underlying one-step transition.
  have hStop :
      goldsteinLineSearchStep φ run.φPrime0 run.ρ run.t (run.state run.terminalIndex) =
        .stop (run.state run.terminalIndex).trial := by
    simpa [GoldsteinLineSearch.step] using run.terminal_stop
  -- The step-stop characterization yields the Goldstein inequalities at the terminal step.
  exact goldsteinLineSearchStep_eq_stop_iff.mp hStop

/-
Copyright (c) 2026 Wanli Ma, Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Wanli Ma, Zichen Wang
Source: https://github.com/wl-ma/MatDecompFormal
-/
import Mathlib.Tactic.SplitIfs

/-!
# Transformation

This file defines goal-directed transformations on arbitrary state types, with
matrix transformations as examples. Each transformation includes an explicit
goal and a search procedure certified to reach it.

A `Transformation` packages the following data:
1.  **Transformation type (`T`)**: the parameter type for a concrete
    transformation. For row swaps, `T` can be a pair of row indices `ι × ι`;
    for a Householder transformation, `T` can be a vector.
2.  **Goal (`Goal`)**: a predicate describing the state the transformation
    aims to make the matrix satisfy. For example,
    “the pivot is nonzero” or “a specific entry in the first column is zero”.
3.  **Decidability (`decGoal`)**: a stored decision procedure for `Goal`
    that allows computations to branch on whether the goal holds.
4.  **Application (`apply`)**: how to apply a concrete transformation instance `t : T` to a matrix.
5.  **Search (`find`)**: a constructive function. If a matrix does not yet satisfy `Goal`, `find`
    can find a concrete transformation `t : T`.
6.  **Reduction (`find_spec`)**: the correctness proof for `find`, ensuring
    that the transformation `t` it finds
    really makes the matrix satisfy `Goal` after application.

In addition, this file defines two ways to compose transformations:
- `compose`: strict sequential composition where every step must be executed.
- `compose_sequential`: flexible sequential composition where only necessary steps are executed.
-/

namespace MatDecompFormal.Abstractions

/--
`Transformation` describes a goal-directed transformation on a state type.

*   `X`: the type of objects being transformed, for example `Matrix ι κ R`.
*   `T`: the type of transformation parameters.
*   `Goal`: the target state the transformation aims to reach, as a predicate.
*   `decGoal`: the stored decision procedure for the goal predicate.
*   `apply`: applies a transformation parameter `t : T` to an object `x : X`.
*   `find`: when object `x` does not satisfy `Goal`, finds a transformation
    parameter `t` that makes it satisfy `Goal`.
*   `find_spec`: proves that the `t` found by `find` is valid.
-/
structure Transformation (X : Type*) where
  /-- The type of transformation parameters. For example, for row swaps, it is `ι × ι`. -/
  T : Type*
  /--
  The target state the transformation aims to reach, for example
  `fun A ↦ A i₀ j₀ ≠ 0`.
  -/
  Goal : X → Prop
  /-- The stored decision procedure for testing whether an object satisfies `Goal`. -/
  [decGoal : DecidablePred Goal]
  /-- Apply the transformation to an object. -/
  apply : T → X → X
  /--
  When the goal has not been reached, find a valid transformation.
  This is the constructive core.
  -/
  find : (x : X) → (h : ¬ Goal x) → T
  /-- Correctness proof for `find`, ensuring that `find` found the correct transformation. -/
  find_spec : ∀ (x : X) (h : ¬ Goal x), Goal (apply (find x h) x)

/--
Strictly sequence `T₁` and `T₂` by applying both transformations in order.
Search starts when `T₂.Goal` fails. The hypothesis `h_precond` gives failure
of `T₁.Goal` at the initial state, and `h_preserves` gives failure of
`T₂.Goal` after applying the parameter found by `T₁.find`. This allows
`T₂.find` to run on the resulting state. Applying the returned pair of
parameters achieves `T₂.Goal`.
-/
def Transformation.compose {X} (T₁ T₂ : Transformation X)
    (h_precond : ∀ x, ¬ T₂.Goal x → ¬ T₁.Goal x)
    (h_preserves : ∀ (x : X) (h₁ : ¬ T₁.Goal x),
      ¬ T₂.Goal x → ¬ T₂.Goal (T₁.apply (T₁.find x h₁) x))
    : Transformation X where
  T := T₁.T × T₂.T
  Goal := T₂.Goal
  decGoal := T₂.decGoal
  apply := fun (t₁, t₂) x ↦ T₂.apply t₂ (T₁.apply t₁ x)
  find := fun x h_goal_not_met ↦
    let h₁ := h_precond x h_goal_not_met
    let t₁_inst := T₁.find x h₁
    let x' := T₁.apply t₁_inst x
    let h₂ := h_preserves x h₁ h_goal_not_met
    let t₂_inst := T₂.find x' h₂
    (t₁_inst, t₂_inst)
  find_spec := by
    intro x h_goal_not_met
    let h₁ := h_precond x h_goal_not_met
    let t₁_inst := T₁.find x h₁
    let x' := T₁.apply t₁_inst x
    let h₂ := h_preserves x h₁ h_goal_not_met
    exact T₂.find_spec x' h₂

/--
Sequence `T₁` and `T₂`, skipping a step when its goal already holds at the
state where it would run. Search starts when `T₂.Goal` fails at the initial
state and uses the stored decision procedures to test each step's goal.
The returned pair of optional parameters uses `none` for a skipped step.
Applying the selected steps in order achieves `T₂.Goal`.
-/
def Transformation.compose_sequential {X} (T₁ T₂ : Transformation X) :
    Transformation X where
  T := Option T₁.T × Option T₂.T
  Goal := T₂.Goal
  decGoal := T₂.decGoal
  apply := fun
    | (some t₁, some t₂) => fun x ↦ T₂.apply t₂ (T₁.apply t₁ x)
    | (some t₁, none)    => fun x ↦ T₁.apply t₁ x
    | (none,    some t₂) => fun x ↦ T₂.apply t₂ x
    | (none,    none)    => fun x ↦ x
  find := fun x h_t2_goal_not_met ↦
    @dite _ (T₁.Goal x) (T₁.decGoal x)
      (fun _ ↦ (none, some (T₂.find x h_t2_goal_not_met)))
      (fun h₁ ↦
        let t₁_inst := T₁.find x h₁
        let x' := T₁.apply t₁_inst x
        @dite _ (T₂.Goal x') (T₂.decGoal x')
          (fun _ ↦ (some t₁_inst, none))
          (fun h₂ ↦ (some t₁_inst, some (T₂.find x' h₂))))
  find_spec := by
    intro x h_t2_goal_not_met
    simp only
    split_ifs with h₁ h₂
    · simp only
      exact T₂.find_spec x h_t2_goal_not_met
    · exact h₂
    · simp only
      let x' := T₁.apply (T₁.find x h₁) x
      exact T₂.find_spec x' h₂

end MatDecompFormal.Abstractions

namespace MatDecompFormal.Framework

/-- The identity transformation on an arbitrary state type uses a `Unit` parameter,
leaves each state unchanged, and has an always-satisfied goal. -/
noncomputable def trivialSquareTransform (X : Type*) : Abstractions.Transformation X where
  T := Unit
  Goal := fun _ => True
  apply _ x := x
  find _ _ := ()
  find_spec := by
    intro _ _
    trivial

end MatDecompFormal.Framework

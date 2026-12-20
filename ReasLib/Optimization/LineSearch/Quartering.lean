/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# Quartering trials for linearly constrained search

The trial sequence starts at the larger of twice the previous step length
and a prescribed parameter. Each subsequent trial divides the preceding
length by four. The first-acceptance predicate records the selected length
and its quartering count, together with rejection of every earlier trial.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 11.
-/

public section

noncomputable section

/-- The initial trial step is the maximum of twice the previous step and the parameter `γ`. -/
@[expose] def linearlyConstrainedQuarteringTrialSeed (γ αPrev : ℝ) : ℝ :=
  max (2 * αPrev) γ

/-- The trial seed is `max (2 * αPrev) γ` for any previous step `αPrev` and parameter `γ`. -/
theorem linearlyConstrainedQuarteringTrialSeed_eq
    (γ αPrev : ℝ) :
    linearlyConstrainedQuarteringTrialSeed γ αPrev = max (2 * αPrev) γ :=
  rfl

/-- The trial step after `m` quarterings is the initial trial seed divided by `4^m`. -/
@[expose] def linearlyConstrainedQuarteringTrialStep (γ αPrev : ℝ) (m : ℕ) : ℝ :=
  linearlyConstrainedQuarteringTrialSeed γ αPrev / (4 : ℝ) ^ m

/-- The indexed trial step is the seed divided by `4^m`. -/
theorem linearlyConstrainedQuarteringTrialStep_eq
    (γ αPrev : ℝ) (m : ℕ) :
    linearlyConstrainedQuarteringTrialStep γ αPrev m =
      linearlyConstrainedQuarteringTrialSeed γ αPrev / (4 : ℝ) ^ m :=
  rfl

/-- The step `α` is the first accepted quartering trial at index `m` if it is the seed
`max (2 * αPrev) γ` divided by `4^m`, satisfies `accepts`, and every earlier trial is rejected. -/
@[expose] def IsLinearlyConstrainedQuarteringAcceptedStep
    (accepts : ℝ → Prop) (γ αPrev α : ℝ) (m : ℕ) : Prop :=
  α = linearlyConstrainedQuarteringTrialStep γ αPrev m ∧
    accepts α ∧
    ∀ j : ℕ, j < m → ¬ accepts (linearlyConstrainedQuarteringTrialStep γ αPrev j)

/-- First acceptance at index `m` is equivalent to taking the trial at `m`, satisfying the
acceptance predicate there, and failing it at every smaller index. -/
theorem isLinearlyConstrainedQuarteringAcceptedStep_iff
    (accepts : ℝ → Prop) (γ αPrev α : ℝ) (m : ℕ) :
    IsLinearlyConstrainedQuarteringAcceptedStep accepts γ αPrev α m ↔
      α = linearlyConstrainedQuarteringTrialStep γ αPrev m ∧
        accepts α ∧
        ∀ j : ℕ, j < m → ¬ accepts (linearlyConstrainedQuarteringTrialStep γ αPrev j) :=
  Iff.rfl

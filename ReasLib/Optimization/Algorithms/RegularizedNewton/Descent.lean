/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.RegularizedNewton.Trajectory
public import ReasLib.Optimization.Algorithms.RegularizedNewton.Acceptance
public import Mathlib.Order.Monotone.Basic

/-!
# Objective descent for relaxed regularized Newton

Suppose the objective at each trial step is at most the regularized model value
and the model value is at most the objective at the current iterate. Along a
relaxed regularized Newton trajectory these inequalities give one-step objective
descent, hence the objective sequence is antitone.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization* (2004), Chapter 4.
-/

public section

universe u

namespace RelaxedRegularizedNewtonIteration

open RegularizedNewton

variable {X : Type u}

/-- Along a relaxed regularized Newton trajectory with update `x_{k+1} = T_{M_k}(x_k)`,
suppose every step satisfies `f (T_{M_k}(x_k)) ≤ \tilde f_{M_k}(x_k)` and every visited model
value `\tilde f_{M_k}(x_k)` underestimates `f(x_k)`. Then `f(x_{k+1}) ≤ f(x_k)` for every
natural index `k`. -/
theorem objectiveSuccLeOfAccepting
    {f : X → ℝ}
    {stepMap : ℝ → X → X}
    {modelValue : ℝ → X → ℝ}
    {L : ℝ}
    (method : RelaxedRegularizedNewtonIteration stepMap L)
    (haccept :
      ∀ k : ℕ,
        method.regularization k ∈ acceptingParameters f stepMap modelValue (method.x k))
    (modelValue_le_objective :
      ∀ k : ℕ, modelValue (method.regularization k) (method.x k) ≤ f (method.x k))
    (k : ℕ) :
    f (method.x (k + 1)) ≤ f (method.x k) := by
  rw [method.x_succ k]
  exact le_trans
    ((mem_acceptingParameters_iff
      f stepMap modelValue (method.x k) (method.regularization k)).1 (haccept k))
    (modelValue_le_objective k)

/-- If every step of a relaxed regularized Newton trajectory passes the acceptance test and every
visited model value underestimates the objective at the current iterate, then the objective
values form an antitone sequence. -/
theorem objectiveAntitoneOfAccepting
    {f : X → ℝ}
    {stepMap : ℝ → X → X}
    {modelValue : ℝ → X → ℝ}
    {L : ℝ}
    (method : RelaxedRegularizedNewtonIteration stepMap L)
    (haccept :
      ∀ k : ℕ,
        method.regularization k ∈ acceptingParameters f stepMap modelValue (method.x k))
    (modelValue_le_objective :
      ∀ k : ℕ, modelValue (method.regularization k) (method.x k) ≤ f (method.x k)) :
    Antitone (fun k ↦ f (method.x k)) :=
  antitone_nat_of_succ_le (objectiveSuccLeOfAccepting method haccept modelValue_le_objective)

end RelaxedRegularizedNewtonIteration

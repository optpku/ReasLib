/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.GradientDescent.Iteration
public import ReasLib.Optimization.LineSearch.Step

/-!
# Gradient descent runs with exact line search

`GradientDescent.IsExactRun` specifies a trajectory with recorded gradients,
directions, and step sizes. Whenever the gradient norm exceeds the positive
tolerance, the direction is the negative gradient and the step size minimizes
the objective along the nonnegative ray in that direction. The run equations
recover the canonical gradient update at each such index.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 3.
-/

public section

namespace GradientDescent

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- An exact gradient descent run starts at `x₀` with positive tolerance `ε` and records
the gradient `g k` at every iterate `x k`. When `ε < ‖g k‖`, the direction `d k` is
the negative gradient, `α k` minimizes the line-search profile over nonnegative step sizes,
and the successor is `x k + α k • d k`. The stopping test is `‖g k‖ ≤ ε`. -/
structure IsExactRun (f : E → ℝ)
    (ε : ℝ) (x₀ : E) (x g d : ℕ → E) (α : ℕ → ℝ) : Prop where
  epsilon_pos : 0 < ε
  x_zero : x 0 = x₀
  hasGradientAt : ∀ k : ℕ, HasGradientAt f (g k) (x k)
  direction_eq : ∀ k, ε < ‖g k‖ → d k = -g k
  exactLineSearch :
    ∀ k, ε < ‖g k‖ → IsExactLineSearchStepOnNonnegativeRay f (x k) (d k) (α k)
  next_eq :
    ∀ k, ε < ‖g k‖ → x (k + 1) = x k + α k • d k

namespace IsExactRun

variable {f : E → ℝ} {ε : ℝ} {x₀ : E} {x g d : ℕ → E} {α : ℕ → ℝ}

/-- The canonical gradient at each iterate is the recorded gradient `g k`. -/
theorem gradient_eq (hMethod : IsExactRun f ε x₀ x g d α) (k : ℕ) :
    gradient f (x k) = g k :=
  (hMethod.hasGradientAt k).gradient

/-- At every nonterminal stage, the recorded search direction is the canonical
steepest-descent direction. -/
theorem direction_eq_canonical (hMethod : IsExactRun f ε x₀ x g d α) {k : ℕ}
    (hNotStopped : ε < ‖g k‖) :
    d k = direction f (x k) := by
  calc
    d k = -g k := hMethod.direction_eq k hNotStopped
    _ = direction f (x k) := by
      simp only [direction, hMethod.gradient_eq k]

/-- At every nonterminal stage, the recorded step size minimizes the profile over
nonnegative step sizes along the canonical steepest-descent direction. -/
theorem exactLineSearch_direction (hMethod : IsExactRun f ε x₀ x g d α) {k : ℕ}
    (hNotStopped : ε < ‖g k‖) :
    IsExactLineSearchStepOnNonnegativeRay f (x k) (direction f (x k)) (α k) := by
  simpa only [hMethod.direction_eq_canonical hNotStopped] using
    hMethod.exactLineSearch k hNotStopped

/-- At every nonterminal stage, the next iterate is the canonical steepest-descent update
with the recorded step size. -/
theorem next_eq_update (hMethod : IsExactRun f ε x₀ x g d α) {k : ℕ}
    (hNotStopped : ε < ‖g k‖) :
    x (k + 1) = update f (α k) (x k) := by
  rw [hMethod.next_eq k hNotStopped, update_apply, hMethod.direction_eq_canonical hNotStopped]

/-- A nonterminal steepest-descent step uses the canonical steepest-descent direction,
exact line search on the nonnegative ray, and the canonical iterate update. -/
theorem step (hMethod : IsExactRun f ε x₀ x g d α) {k : ℕ}
    (hNotStopped : ε < ‖g k‖) :
    d k = direction f (x k) ∧
      IsExactLineSearchStepOnNonnegativeRay f (x k) (direction f (x k)) (α k) ∧
      x (k + 1) = update f (α k) (x k) :=
  ⟨hMethod.direction_eq_canonical hNotStopped, hMethod.exactLineSearch_direction hNotStopped,
    hMethod.next_eq_update hNotStopped⟩

/-- A positive tolerance, the prescribed initial iterate, and correct recorded gradients
give an exact gradient descent run when each nonterminal step uses the canonical direction,
minimizes the profile on the nonnegative ray, and follows the canonical update. -/
def of_steps (hε : 0 < ε) (h₀ : x 0 = x₀)
    (hGradient : ∀ k : ℕ, HasGradientAt f (g k) (x k))
    (hStep : ∀ k : ℕ, ε < ‖g k‖ →
      d k = direction f (x k) ∧
        IsExactLineSearchStepOnNonnegativeRay f (x k) (direction f (x k)) (α k) ∧
        x (k + 1) = update f (α k) (x k)) :
    IsExactRun f ε x₀ x g d α where
  epsilon_pos := hε
  x_zero := h₀
  hasGradientAt := hGradient
  direction_eq k hk := by
    simpa only [direction, (hGradient k).gradient] using (hStep k hk).1
  exactLineSearch k hk := by
    rw [(hStep k hk).1]
    exact (hStep k hk).2.1
  next_eq k hk := by
    rw [(hStep k hk).1, ← update_apply]
    exact (hStep k hk).2.2

end IsExactRun

end GradientDescent

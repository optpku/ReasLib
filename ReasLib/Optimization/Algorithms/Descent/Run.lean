/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import ReasLib.Optimization.LineSearch.DescentDirection

/-!
# Descent runs and the gradient-norm stopping test

A descent run records the iterates, directions, and step sizes for a real objective
on a complete real inner-product space. While the gradient norm exceeds a positive
tolerance, a positive step along a descent direction strictly decreases the objective.
The run laws give a negative inner product between the gradient and each direction
used before the stopping test holds.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 1.
-/

public section

noncomputable section

namespace Descent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A descent run for a real-valued objective `f` on a complete real inner-product space.
It records a positive tolerance `ε`, an initial point `x0`, iterates `x`, directions `d`,
and step sizes `α`, with `x 0 = x0` and `f` differentiable at every iterate. At each index
`k` where `ε < ‖gradient f (x k)‖`, the direction `d k` is a descent direction, `α k` is
positive, and the next iterate is the trial point `x k + α k • d k`, where the objective
value is strictly lower. -/
structure Run (f : E → ℝ) where
  ε : ℝ
  x0 : E
  x : ℕ → E
  d : ℕ → E
  α : ℕ → ℝ
  epsilon_pos : 0 < ε
  x_zero : x 0 = x0
  differentiableAt : ∀ k : ℕ, DifferentiableAt ℝ f (x k)
  descentDirection :
    ∀ k : ℕ, ε < ‖gradient f (x k)‖ → IsDescentDirectionAt f (x k) (d k)
  stepSize_pos :
    ∀ k : ℕ, ε < ‖gradient f (x k)‖ → 0 < α k
  objectiveDecrease :
    ∀ k : ℕ, ε < ‖gradient f (x k)‖ → f (x k + α k • d k) < f (x k)
  update :
    ∀ k : ℕ, ε < ‖gradient f (x k)‖ → x (k + 1) = x k + α k • d k

namespace Run

variable {f : E → ℝ}

/-- The sequence of iterates recorded by a descent run. -/
@[expose] def iterates (A : Run f) : ℕ → E :=
  A.x

/-- Evaluating the iterate sequence at `k` gives the recorded point `A.x k`. -/
theorem iterates_apply (A : Run f) (k : ℕ) :
    A.iterates k = A.x k := rfl

/-- Differentiability at each iterate gives the canonical gradient of `f` there. -/
theorem hasGradientAt (A : Run f) (k : ℕ) :
    HasGradientAt f (gradient f (A.x k)) (A.x k) :=
  (A.differentiableAt k).hasGradientAt

/-- The stopping test at index `k` holds when the gradient norm at `A.x k` is at most
the tolerance `A.ε`. -/
@[expose] def terminatedAt (A : Run f) (k : ℕ) : Prop :=
  ‖gradient f (A.x k)‖ ≤ A.ε

/-- The run meets its stopping test at `k` exactly when the gradient norm at `A.x k`
is at most `A.ε`. -/
theorem terminatedAt_iff (A : Run f) (k : ℕ) :
    A.terminatedAt k ↔ ‖gradient f (A.x k)‖ ≤ A.ε := Iff.rfl

/-- At an index where the gradient norm exceeds the tolerance, the run takes a positive
step along a descent direction to a trial point with strictly lower objective value,
and that trial point is the next iterate. -/
theorem step (A : Run f) {k : ℕ} (hNotStopped : A.ε < ‖gradient f (A.x k)‖) :
    IsDescentDirectionAt f (A.x k) (A.d k) ∧
      0 < A.α k ∧
      f (A.x k + A.α k • A.d k) < f (A.x k) ∧
      A.x (k + 1) = A.x k + A.α k • A.d k :=
  ⟨A.descentDirection k hNotStopped, A.stepSize_pos k hNotStopped,
    A.objectiveDecrease k hNotStopped, A.update k hNotStopped⟩

/-- If the gradient norm exceeds the tolerance at index `k`, the gradient at that iterate
has strictly negative inner product with the step direction `A.d k`. -/
theorem step_inner_gradient_neg (A : Run f) {k : ℕ}
    (hNotStopped : A.ε < ‖gradient f (A.x k)‖) :
    inner ℝ (gradient f (A.x k)) (A.d k) < 0 :=
  (A.step hNotStopped).1.inner_gradient_neg

end Run

end Descent

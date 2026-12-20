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
# Barzilai–Borwein gradient method

A run follows the negative gradient at each iterate whose gradient norm exceeds
the stopping tolerance. The initial step uses a line search. Later step sizes use
one of two quotients, `⟪s, s⟫ / ⟪s, y⟫` or `⟪s, y⟫ / ⟪y, y⟫`, where `s` is the
change in the iterate and `y` is the change in the gradient. Each rule requires
its denominator to be nonzero.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 3.
-/

@[expose] public section

namespace GradientDescent

universe u

section StepSize

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The first Barzilai–Borwein step size is ⟪s, s⟫ / ⟪s, y⟫, where `s = xk - xkm1`
and `y = gk - gkm1`, with nonzero denominator. -/
def IsBarzilaiBorweinStepSize1 (xk xkm1 gk gkm1 : E) (αk : ℝ) : Prop :=
  inner ℝ (xk - xkm1) (gk - gkm1) ≠ 0 ∧
    αk =
      inner ℝ (xk - xkm1) (xk - xkm1) /
        inner ℝ (xk - xkm1) (gk - gkm1)

/-- The second Barzilai–Borwein step size is ⟪s, y⟫ / ⟪y, y⟫, where `s = xk - xkm1`
and `y = gk - gkm1`, with nonzero denominator. -/
def IsBarzilaiBorweinStepSize2 (xk xkm1 gk gkm1 : E) (αk : ℝ) : Prop :=
  inner ℝ (gk - gkm1) (gk - gkm1) ≠ 0 ∧
    αk =
      inner ℝ (xk - xkm1) (gk - gkm1) /
        inner ℝ (gk - gkm1) (gk - gkm1)

/-- A Barzilai–Borwein step size satisfies either of the two spectral quotient rules
with its corresponding nonzero-denominator condition. -/
def IsBarzilaiBorweinStepSize (xk xkm1 gk gkm1 : E) (αk : ℝ) : Prop :=
  IsBarzilaiBorweinStepSize1 xk xkm1 gk gkm1 αk ∨
    IsBarzilaiBorweinStepSize2 xk xkm1 gk gkm1 αk

end StepSize

section Method

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A Barzilai–Borwein run starts from `x0` in a real Hilbert space and records the gradient
of `f` at every iterate. A stage with `‖g k‖ > ε` takes a steepest-descent step, using a positive
line-search step with strict decrease at index zero and either spectral quotient at later indices.
The stopping tolerance `ε` is positive. -/
structure BarzilaiBorwein (E : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] where
  f : E → ℝ
  x0 : E
  ε : ℝ
  x : ℕ → E
  g : ℕ → E
  α : ℕ → ℝ
  x_zero : x 0 = x0
  epsilon_pos : 0 < ε
  hasGradientAt : ∀ k : ℕ, HasGradientAt f (g k) (x k)
  initialLineSearch :
    ε < ‖g 0‖ →
      IsLineSearchStep f (x 0) (direction f (x 0)) (α 0)
  initialUpdate :
    ε < ‖g 0‖ →
      x 1 = update f (α 0) (x 0)
  laterStepSize :
    ∀ k : ℕ, ε < ‖g (k + 1)‖ →
      IsBarzilaiBorweinStepSize (x (k + 1)) (x k) (g (k + 1)) (g k) (α (k + 1))
  laterUpdate :
    ∀ k : ℕ, ε < ‖g (k + 1)‖ →
      x (k + 2) = update f (α (k + 1)) (x (k + 1))

namespace BarzilaiBorwein

/-- The iterate sequence of a Barzilai–Borwein run. -/
def iterates (run : BarzilaiBorwein E) : ℕ → E :=
  run.x

/-- Evaluating the iterate map at `k` gives the recorded iterate at that index. -/
theorem iterates_apply (run : BarzilaiBorwein E) (k : ℕ) :
    run.iterates k = run.x k := rfl

/-- The explicit gradient data in a Barzilai-Borwein run agree with the canonical gradient. -/
theorem gradient_eq (run : BarzilaiBorwein E) (k : ℕ) :
    gradient run.f (run.x k) = run.g k :=
  (run.hasGradientAt k).gradient

/-- If the initial gradient norm exceeds the tolerance, the initial step size satisfies the
line-search condition and the next iterate is the corresponding steepest-descent update. -/
theorem initialStep
    (run : BarzilaiBorwein E) (hNotStopped : run.ε < ‖run.g 0‖) :
    IsLineSearchStep run.f (run.x 0) (direction run.f (run.x 0)) (run.α 0) ∧
      run.x 1 = update run.f (run.α 0) (run.x 0) :=
  ⟨run.initialLineSearch hNotStopped, run.initialUpdate hNotStopped⟩

/-- If the gradient norm at `k + 1` exceeds the tolerance, the step size satisfies a
Barzilai–Borwein quotient rule and the next iterate is the corresponding steepest-descent update. -/
theorem laterStep
    (run : BarzilaiBorwein E) (k : ℕ) (hNotStopped : run.ε < ‖run.g (k + 1)‖) :
    IsBarzilaiBorweinStepSize (run.x (k + 1)) (run.x k) (run.g (k + 1)) (run.g k)
        (run.α (k + 1)) ∧
      run.x (k + 2) = update run.f (run.α (k + 1)) (run.x (k + 1)) :=
  ⟨run.laterStepSize k hNotStopped, run.laterUpdate k hNotStopped⟩

end BarzilaiBorwein

end Method

end GradientDescent

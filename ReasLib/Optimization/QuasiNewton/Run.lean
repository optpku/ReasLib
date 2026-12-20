/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import ReasLib.Optimization.QuasiNewton.Secant

/-!
# Runs of the quasi-Newton minimization method

A run records iterates, gradients, inverse Hessian approximations, search
directions, and step sizes. Above the gradient-norm stopping threshold it takes
a positive step along the negative approximate inverse applied to the gradient.
The next inverse approximation sends the gradient difference to the actual
displacement. At or below the threshold the iterate stays fixed, and every tail
of a run satisfies the same laws.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 5.
-/

public section

namespace QuasiNewton

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The quasi-Newton laws for specified iterate, inverse approximation, gradient,
direction and step-size sequences. At a nonterminal stage the next inverse
approximation sends the gradient difference to the realized displacement.
At the stopping threshold the next iterate stays fixed. -/
structure Run (f : E → ℝ) (ε : ℝ) (x : ℕ → E) (H : ℕ → E →ₗ[ℝ] E)
    (g d : ℕ → E) (α : ℕ → ℝ) : Prop where
  epsilon_nonneg : 0 ≤ ε
  hasGradientAt (k : ℕ) : HasGradientAt f (g k) (x k)
  direction_eq (k : ℕ) (hk : ε < ‖g k‖) : d k = -(H k (g k))
  stepSize_pos (k : ℕ) (hk : ε < ‖g k‖) : 0 < α k
  update (k : ℕ) (hk : ε < ‖g k‖) : x (k + 1) = x k + α k • d k
  stationaryContinuation (k : ℕ) (hk : ‖g k‖ ≤ ε) : x (k + 1) = x k
  quasiNewtonEquation (k : ℕ) (hk : ε < ‖g k‖) :
    satisfiesQuasiNewtonEquation (H (k + 1)) (g (k + 1) - g k) (x (k + 1) - x k)

namespace Run

variable {f : E → ℝ} {ε : ℝ} {x : ℕ → E} {H : ℕ → E →ₗ[ℝ] E} {g d : ℕ → E} {α : ℕ → ℝ}

/-- Restarting at any recorded iterate preserves all the quasi-Newton laws. -/
def tail (h : Run f ε x H g d α) (m : ℕ) :
    Run f ε (fun k ↦ x (m + k)) (fun k ↦ H (m + k)) (fun k ↦ g (m + k))
      (fun k ↦ d (m + k)) (fun k ↦ α (m + k)) where
  epsilon_nonneg := h.epsilon_nonneg
  hasGradientAt k := h.hasGradientAt (m + k)
  direction_eq k := h.direction_eq (m + k)
  stepSize_pos k := h.stepSize_pos (m + k)
  update k := h.update (m + k)
  stationaryContinuation k := h.stationaryContinuation (m + k)
  quasiNewtonEquation k := h.quasiNewtonEquation (m + k)

/-- Direction, positive step size, iterate update and inverse secant law at a nonterminal stage. -/
theorem stepSpec (h : Run f ε x H g d α) {k : ℕ} (hk : ε < ‖g k‖) :
    d k = -(H k (g k)) ∧ 0 < α k ∧ x (k + 1) = x k + α k • d k ∧
      satisfiesQuasiNewtonEquation (H (k + 1)) (g (k + 1) - g k) (x (k + 1) - x k) :=
  ⟨h.direction_eq k hk, h.stepSize_pos k hk, h.update k hk, h.quasiNewtonEquation k hk⟩

/-- The next inverse approximation takes the gradient difference to the realized step. -/
theorem quasiNewtonEquation_apply (h : Run f ε x H g d α) {k : ℕ} (hk : ε < ‖g k‖) :
    H (k + 1) (g (k + 1) - g k) = x (k + 1) - x k :=
  h.quasiNewtonEquation k hk

end Run

end QuasiNewton

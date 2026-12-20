/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Inexact Newton sequences

An inexact Newton step solves the equation obtained by linearizing `F = 0`
at the current iterate up to an additive residual. The residual norm is
bounded by a forcing coefficient times the norm of the current function
value, and the next iterate adds the step to the current point.

The module exposes the derivative, step, and residual equations and gives
a big-O estimate for the residual sequence when the forcing coefficients
are nonnegative.
-/

public section

open Filter Asymptotics

section InexactNewtonMethod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sequences `x k`, `s k`, `r k`, and `ηSeq k` are generated
by the inexact Newton method for `F : E → E` when `F` is Fréchet differentiable at each
iterate `x k`, the inexact Newton equation `fderiv ℝ F (x k) (s k) = -F (x k) + r k` holds, the
residual bound `‖r k‖ ≤ ηSeq k * ‖F (x k)‖` is satisfied, and the update is
`x (k + 1) = x k + s k`. -/
@[expose] def IsInexactNewtonSequence
    (F : E → E) (x s r : ℕ → E) (ηSeq : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, HasFDerivAt F (fderiv ℝ F (x k)) (x k)) ∧
    (∀ k : ℕ, fderiv ℝ F (x k) (s k) = -F (x k) + r k) ∧
    (∀ k : ℕ, ‖r k‖ ≤ ηSeq k * ‖F (x k)‖) ∧
    ∀ k : ℕ, x (k + 1) = x k + s k

/-- An inexact Newton sequence is characterized by differentiability at each iterate,
the inexact Newton equation, the residual forcing bound, and the successor update. -/
theorem isInexactNewtonSequence_iff
    (F : E → E) (x s r : ℕ → E) (ηSeq : ℕ → ℝ) :
    IsInexactNewtonSequence F x s r ηSeq ↔
      (∀ k : ℕ, HasFDerivAt F (fderiv ℝ F (x k)) (x k)) ∧
        (∀ k : ℕ, fderiv ℝ F (x k) (s k) = -F (x k) + r k) ∧
        (∀ k : ℕ, ‖r k‖ ≤ ηSeq k * ‖F (x k)‖) ∧
        (∀ k : ℕ, x (k + 1) = x k + s k) :=
  Iff.rfl

namespace IsInexactNewtonSequence

/-- An inexact Newton sequence records the derivative, linear-system, residual, and update
conditions. -/
theorem spec
    {F : E → E} {x s r : ℕ → E} {ηSeq : ℕ → ℝ}
    (h : IsInexactNewtonSequence F x s r ηSeq) :
    (∀ k : ℕ, HasFDerivAt F (fderiv ℝ F (x k)) (x k)) ∧
      (∀ k : ℕ, fderiv ℝ F (x k) (s k) = -F (x k) + r k) ∧
      (∀ k : ℕ, ‖r k‖ ≤ ηSeq k * ‖F (x k)‖) ∧
      (∀ k : ℕ, x (k + 1) = x k + s k) :=
  h

/-- `F` is Fréchet differentiable at each iterate of an inexact Newton sequence. -/
theorem hasFDerivAt
    {F : E → E} {x s r : ℕ → E} {ηSeq : ℕ → ℝ}
    (h : IsInexactNewtonSequence F x s r ηSeq) (k : ℕ) :
    HasFDerivAt F (fderiv ℝ F (x k)) (x k) :=
  h.spec.1 k

/-- Each step of an inexact Newton sequence satisfies the inexact Newton linear system. -/
theorem linearSystem
    {F : E → E} {x s r : ℕ → E} {ηSeq : ℕ → ℝ}
    (h : IsInexactNewtonSequence F x s r ηSeq) (k : ℕ) :
    fderiv ℝ F (x k) (s k) = -F (x k) + r k :=
  h.spec.2.1 k

/-- Each residual in an inexact Newton sequence satisfies the forcing bound. -/
theorem residualBound
    {F : E → E} {x s r : ℕ → E} {ηSeq : ℕ → ℝ}
    (h : IsInexactNewtonSequence F x s r ηSeq) (k : ℕ) :
    ‖r k‖ ≤ ηSeq k * ‖F (x k)‖ :=
  h.spec.2.2.1 k

/-- For nonnegative forcing terms, the pointwise residual bound of an inexact Newton sequence
gives the asymptotic estimate `‖r k‖ = O(ηSeq k * ‖F (x k)‖)` at `k → ∞`. -/
theorem residual_isBigO
    {F : E → E} {x s r : ℕ → E} {ηSeq : ℕ → ℝ}
    (h : IsInexactNewtonSequence F x s r ηSeq)
    (hη_nonneg : ∀ k : ℕ, 0 ≤ ηSeq k) :
    (fun k ↦ ‖r k‖) =O[atTop] fun k ↦ ηSeq k * ‖F (x k)‖ :=
  isBigO_of_le atTop fun k ↦ by
    rw [Real.norm_of_nonneg (norm_nonneg (r k)),
      Real.norm_of_nonneg (mul_nonneg (hη_nonneg k) (norm_nonneg (F (x k))))]
    exact h.residualBound k

/-- The iterates of an inexact Newton sequence update by the Newton step. -/
theorem update
    {F : E → E} {x s r : ℕ → E} {ηSeq : ℕ → ℝ}
    (h : IsInexactNewtonSequence F x s r ηSeq) (k : ℕ) :
    x (k + 1) = x k + s k :=
  h.spec.2.2.2 k

/-- The residual is the defect `fderiv ℝ F (x k) (s k) + F (x k)` of the exact Newton
equation. -/
theorem residual_eq
    {F : E → E} {x s r : ℕ → E} {ηSeq : ℕ → ℝ}
    (h : IsInexactNewtonSequence F x s r ηSeq) (k : ℕ) :
    r k = fderiv ℝ F (x k) (s k) + F (x k) := by
  calc
    r k = r k + (-F (x k) + F (x k)) := by simp
    _ = (-F (x k) + r k) + F (x k) := by ac_rfl
    _ = fderiv ℝ F (x k) (s k) + F (x k) := by rw [← h.linearSystem k]

end IsInexactNewtonSequence

end InexactNewtonMethod

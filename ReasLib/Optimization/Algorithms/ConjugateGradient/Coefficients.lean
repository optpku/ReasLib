/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Nonlinear conjugate-gradient coefficients

This module defines the Dai–Yuan, Fletcher–Reeves, and signed Polak–Ribière
coefficients and their sequences along iterates. Dai–Yuan divides the next
squared gradient norm by the pairing of the gradient change with the current
direction. Fletcher–Reeves uses the ratio of consecutive squared gradient
norms. Polak–Ribière pairs the next gradient with the gradient change and
divides by the current squared gradient norm.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 4.
-/

public section

universe u

namespace NonlinearConjugateGradient

open scoped Gradient

noncomputable section

/-- The Dai–Yuan coefficient divides the squared norm of the next gradient by the inner
product of the gradient change with the current search direction. -/
@[expose] def daiYuanCoefficient {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g gNext p : E) : ℝ :=
  ‖gNext‖ ^ (2 : ℕ) / inner ℝ (gNext - g) p

/-- The Fletcher–Reeves coefficient is the ratio of the squared norms of the next and
current gradients. -/
@[expose] def fletcherReevesCoefficient {E : Type u} [NormedAddCommGroup E]
    (g gNext : E) : ℝ :=
  ‖gNext‖ ^ (2 : ℕ) / ‖g‖ ^ (2 : ℕ)

/-- The signed Polak–Ribière coefficient divides the inner product of the next gradient
with the gradient change by the squared norm of the current gradient. -/
@[expose] def polakRibiereCoefficient {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g gNext : E) : ℝ :=
  inner ℝ gNext (gNext - g) / ‖g‖ ^ (2 : ℕ)

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (f : E → ℝ) (x p : ℕ → E)

/-- The Dai–Yuan nonlinear conjugate-gradient coefficient sequence for the objective `f`,
iterates `x`, and search directions `p` uses consecutive gradients at each index. -/
@[expose] def daiYuanBeta : ℕ → ℝ :=
  fun k ↦ daiYuanCoefficient (∇ f (x k)) (∇ f (x (k + 1))) (p k)

/-- At index `k`, the Dai–Yuan coefficient divides the squared norm of the next gradient
by the inner product of the gradient change with `p k`. -/
@[simp] theorem daiYuanBeta_apply (k : ℕ) :
    daiYuanBeta f x p k =
      ‖∇ f (x (k + 1))‖ ^ 2 / inner ℝ (∇ f (x (k + 1)) - ∇ f (x k)) (p k) :=
  rfl

/-- The Fletcher–Reeves nonlinear conjugate-gradient coefficient sequence for the objective
`f` and iterates `x` uses the squared-norm ratio of consecutive gradients. -/
@[expose] def fletcherReevesBeta : ℕ → ℝ :=
  fun k ↦ fletcherReevesCoefficient (∇ f (x k)) (∇ f (x (k + 1)))

/-- At index `k`, the Fletcher–Reeves coefficient is the ratio of the squared gradient
norms at `x (k + 1)` and `x k`. -/
@[simp] theorem fletcherReevesBeta_apply (k : ℕ) :
    fletcherReevesBeta f x k =
      ‖∇ f (x (k + 1))‖ ^ 2 / ‖∇ f (x k)‖ ^ 2 :=
  rfl

/-- The Polak–Ribière nonlinear conjugate-gradient coefficient sequence for the objective
`f` and iterates `x` uses the signed coefficient of each pair of consecutive gradients. -/
@[expose] def polakRibiereBeta : ℕ → ℝ :=
  fun k ↦ polakRibiereCoefficient (∇ f (x k)) (∇ f (x (k + 1)))

/-- At index `k`, the Polak–Ribière coefficient divides the inner product of the next
gradient with the gradient change by the squared gradient norm at `x k`. -/
@[simp] theorem polakRibiereBeta_apply (k : ℕ) :
    polakRibiereBeta f x k =
      inner ℝ (∇ f (x (k + 1))) (∇ f (x (k + 1)) - ∇ f (x k)) / ‖∇ f (x k)‖ ^ 2 :=
  rfl

end

end NonlinearConjugateGradient

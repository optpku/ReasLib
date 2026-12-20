/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Order.Filter.Extr
public import ReasLib.Analysis.Optimization.CubicObjective
import Mathlib.Tactic.Ring

/-!
# Estimating sequences for cubic Newton methods

Each estimating function is affine plus the centered cubic penalty
`(C / 6) * ‖y - x0‖^3`. The sequence records a global minimizer of each
function and a scale updated by adding the stage increment.

At the minimizer, the scaled objective is bounded above by the minimum
of the estimating function. At any test point, the estimating function
is bounded above by the scaled objective plus a centered cubic error
with coefficient `(2 * L3 + C) / 6`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 4.
-/

@[expose] public section

noncomputable section

namespace CubicNewton

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The cubic estimating functions built from a sequence of affine parts `ℓ_k`, a base point `x0`,
and a cubic regularization parameter `C`. Each affine part `ℓ_k` is cubically regularized with parameter
`C / 2` so that the penalty
term is `(C / 6) ‖x - x0‖^3`. -/
abbrev estimatingFunction
    (affinePart : ℕ → E →ᵃ[ℝ] ℝ) (C : ℝ) (x0 : E) :
    ℕ → E → ℝ :=
  fun k ↦ cubicallyRegularizedObjective (affinePart k) (C / 2) x0

/-- Evaluating the cubic-Newton estimating function at stage `k` recovers
`ℓ_k(x) + (C / 6) ‖x - x0‖^3`. -/
@[simp] theorem estimatingFunction_apply
    (affinePart : ℕ → E →ᵃ[ℝ] ℝ) (C : ℝ) (x0 : E) (k : ℕ) (x : E) :
    estimatingFunction affinePart C x0 k x =
      affinePart k x + (C / 6) * ‖x - x0‖ ^ (3 : ℕ) := by
  rw [estimatingFunction, cubicallyRegularizedObjective_apply]
  ring

/-- A cubic Newton estimating sequence for `f` centered at `x0` consists of affine parts
`ℓ_k`, global minimizers `x_k` of `ψ_k(x) = ℓ_k(x) + (C / 6) ‖x - x0‖^3`, and
scales `A_k` with increments `a_k` satisfying `A_{k+1} = A_k + a_k`. The minimum
of each `ψ_k` is at least `A_k f(x_k)`, and its pointwise upper estimate is
`A_k f(y) + ((2 * L3 + C) / 6) ‖y - x0‖^3`. -/
structure EstimatingSequence
    (f : E → ℝ) (x0 : E) (L3 C : ℝ) where
  /-- The affine parts `ℓ_k` of the estimating functions `ψ_k`. -/
  affinePart : ℕ → E →ᵃ[ℝ] ℝ
  /-- The minimizing points `x_k`. -/
  x : ℕ → E
  /-- The scaling parameters `A_k`. -/
  A : ℕ → ℝ
  /-- The increments `a_k` in the recursion `A_{k+1} = A_k + a_k`. -/
  a : ℕ → ℝ
  /-- The scaling parameters satisfy `A_{k+1} = A_k + a_k`. -/
  A_succ (k : ℕ) : A (k + 1) = A k + a k
  /-- Each point `x_k` globally minimizes the estimating function `ψ_k`. -/
  x_isMin (k : ℕ) :
    IsMinOn (estimatingFunction affinePart C x0 k) Set.univ (x k)
  /-- The scaled objective value at `x_k` is at most the minimum `ψ_k(x_k) = ψ_k^*`. -/
  value_lower (k : ℕ) :
    A k * f (x k) ≤ estimatingFunction affinePart C x0 k (x k)
  /-- Every estimating function is bounded above by
  `A_k f(x) + ((2 L₃ + C) / 6) ‖x - x0‖^3`. -/
  upper_bound (k : ℕ) (y : E) :
    estimatingFunction affinePart C x0 k y ≤
      A k * f y + ((2 * L3 + C) / 6) * ‖y - x0‖ ^ (3 : ℕ)

namespace EstimatingSequence

variable {f : E → ℝ} {x0 : E} {L3 C : ℝ}

/-- The estimating functions `ψ_k` associated with the affine parts of a cubic Newton
estimating sequence. -/
def psi (sequence : EstimatingSequence f x0 L3 C) : ℕ → E → ℝ :=
  estimatingFunction sequence.affinePart C x0

/-- Evaluating `ψ_k` at `y` adds the centered cubic penalty to the affine part at stage `k`. -/
@[simp] theorem psi_apply
    (sequence : EstimatingSequence f x0 L3 C) (k : ℕ) (y : E) :
    sequence.psi k y =
      sequence.affinePart k y + (C / 6) * ‖y - x0‖ ^ (3 : ℕ) :=
  estimatingFunction_apply sequence.affinePart C x0 k y

/-- The distinguished point `x_k` globally minimizes the estimating function `ψ_k`. -/
theorem isMinOn
    (sequence : EstimatingSequence f x0 L3 C) (k : ℕ) :
    IsMinOn (sequence.psi k) Set.univ (sequence.x k) :=
  sequence.x_isMin k

/-- The minimum of `ψ_k` is at least the scaled objective value `A_k f(x_k)`. -/
theorem value_lower_apply
    (sequence : EstimatingSequence f x0 L3 C) (k : ℕ) :
    sequence.A k * f (sequence.x k) ≤ sequence.psi k (sequence.x k) :=
  sequence.value_lower k

/-- At each test point `y`, the estimating function is bounded by the scaled objective value
plus the cubic penalty with coefficient `(2 * L3 + C) / 6`. -/
theorem upper_bound_apply
    (sequence : EstimatingSequence f x0 L3 C) (k : ℕ) (y : E) :
    sequence.psi k y ≤
      sequence.A k * f y + ((2 * L3 + C) / 6) * ‖y - x0‖ ^ (3 : ℕ) :=
  sequence.upper_bound k y

end EstimatingSequence

end CubicNewton

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Range
public import ReasLib.Optimization.EstimatingWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Accelerated gradient recurrence

The recurrence on a real Hilbert space relates the main iterates to the interpolation
points, estimating-sequence centers and curvature parameters. The interpolation
coefficient solves a quadratic relation involving the next curvature. The scheme
also requires objective decrease from the interpolation point by at least the
squared gradient norm divided by twice the smoothness parameter.

The estimating-sequence weights are positive and express the curvature gap to
the strong-convexity parameter as a multiple of its initial value.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 2.
-/

@[expose] public section

open scoped BigOperators Gradient

noncomputable section

namespace ReasLib.Optimization

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The recurrence data for an accelerated optimal method on a real Hilbert space. The sequences
`x`, `y`, `v`, `alpha`, and `gamma` satisfy the initialization, coefficient equation, curvature
update, interpolation formula, and center update laws. -/
structure AcceleratedGradientRecurrence
    (f : E → ℝ) (L mu : ℝ) (x0 : E) (gamma0 : ℝ) where
  /-- The smoothness parameter is positive. -/
  L_pos : 0 < L
  /-- The strong-convexity parameter is nonnegative. -/
  mu_nonneg : 0 ≤ mu
  /-- The initial curvature parameter is positive. -/
  gamma0_pos : 0 < gamma0
  /-- The main iterate sequence. -/
  x : ℕ → E
  /-- The auxiliary interpolation points. -/
  y : ℕ → E
  /-- The estimating-sequence centers. -/
  v : ℕ → E
  /-- The interpolation coefficients `alpha_k`. -/
  alpha : ℕ → ℝ
  /-- The curvature parameters `γ_k`. -/
  gamma : ℕ → ℝ
  /-- The method starts from the prescribed initial point `x0`. -/
  x_zero : x 0 = x0
  /-- The auxiliary sequence is initialized by `v₀ = x₀`. -/
  v_zero : v 0 = x0
  /-- The curvature sequence starts from the prescribed initial value `γ₀ = gamma0`. -/
  gamma_zero : gamma 0 = gamma0
  /-- Each interpolation coefficient lies strictly between `0` and `1`. -/
  alpha_mem_Ioo : ∀ k : ℕ, alpha k ∈ Set.Ioo (0 : ℝ) 1
  /-- The interpolation coefficient satisfies the quadratic curvature relation. -/
  alpha_equation : ∀ k : ℕ,
    L * alpha k ^ (2 : ℕ) = (1 - alpha k) * gamma k + alpha k * mu
  /-- The next curvature interpolates between the current curvature and `mu`. -/
  gamma_succ : ∀ k : ℕ,
    gamma (k + 1) = (1 - alpha k) * gamma k + alpha k * mu
  /-- The point `y_k` interpolates between the current center and the current iterate. -/
  y_eq : ∀ k : ℕ,
    y k =
      (1 / (gamma k + alpha k * mu)) •
        ((alpha k * gamma k) • v k + gamma (k + 1) • x k)
  /-- The next center combines the current center, the interpolation point, and the gradient. -/
  v_succ : ∀ k : ℕ,
    v (k + 1) =
      (1 / (gamma (k + 1))) •
        (((1 - alpha k) * gamma k) • v k +
          (alpha k * mu) • y k -
          alpha k • ∇ f (y k))

/-- An optimal-method recurrence on a real Hilbert space in which each next iterate decreases the
objective from its interpolation point by at least `(1 / (2 * L)) * ‖∇ f (y k)‖ ^ 2`. -/
structure AcceleratedGradientScheme
    (f : E → ℝ) (L mu : ℝ) (x0 : E) (gamma0 : ℝ)
    extends toOptimalMethodRecurrence : AcceleratedGradientRecurrence f L mu x0 gamma0 where
  /-- The objective decreases from the interpolation point by at least the gradient term. -/
  x_succ_le : ∀ k : ℕ,
    f (x (k + 1)) ≤ f (y k) - (1 / (2 * L)) * ‖∇ f (y k)‖ ^ (2 : ℕ)

variable {f : E → ℝ} {L mu : ℝ} {x0 : E} {gamma0 : ℝ}

namespace AcceleratedGradientRecurrence

/-- The main iterate sequence of an optimal-method recurrence. -/
def iterates (method : AcceleratedGradientRecurrence f L mu x0 gamma0) : ℕ → E :=
  method.x

/-- The estimating-sequence weight `λₖ` canonically attached to an optimal-method recurrence. -/
def weight
    (method : AcceleratedGradientRecurrence f L mu x0 gamma0) : ℕ → ℝ :=
  estimatingWeight method.alpha

/-- The estimating-sequence weight starts from `λ₀ = 1`. -/
@[simp] theorem weight_zero
    (method : AcceleratedGradientRecurrence f L mu x0 gamma0) :
    method.weight 0 = 1 :=
  rfl

/-- The estimating-sequence weight satisfies `λₖ₊₁ = (1 - αₖ) λₖ`. -/
@[simp] theorem weight_succ
    (method : AcceleratedGradientRecurrence f L mu x0 gamma0) (k : ℕ) :
    method.weight (k + 1) = (1 - method.alpha k) * method.weight k :=
  rfl

section WeightedAverage

variable {F : Type*} [AddCommMonoid F] [Module ℝ F]

/-- For samples `z i` in a real module, the weighted average at `k` is
`(λₖ / (1 - λₖ)) • ∑ i ∈ Finset.range k, (αᵢ / λᵢ₊₁) • z i`. Division is total,
so the same formula applies at `k = 0` and gives zero there. -/
def weightedAverage
    (method : AcceleratedGradientRecurrence f L mu x0 gamma0)
    (z : ℕ → F) (k : ℕ) : F :=
  let lam := method.weight k
  (lam / (1 - lam)) •
    ∑ i ∈ Finset.range k, (method.alpha i / method.weight (i + 1)) • z i

end WeightedAverage

/-- The curvature update `γ_{k+1}` can equally be written as `L * alpha_k^2`. -/
theorem gamma_succ_eq_L_mul_sq
    (method : AcceleratedGradientRecurrence f L mu x0 gamma0) (k : ℕ) :
    method.gamma (k + 1) = L * method.alpha k ^ (2 : ℕ) := by
  exact (method.gamma_succ k).trans (method.alpha_equation k).symm

/-- Every interpolation coefficient in an optimal-method recurrence is positive. -/
theorem alpha_pos
    (method : AcceleratedGradientRecurrence f L mu x0 gamma0) (k : ℕ) :
    0 < method.alpha k := by
  exact (method.alpha_mem_Ioo k).1

/-- Every canonical estimating-sequence weight stays positive because each update factor
`1 - αₖ` lies in `(0, 1)`. -/
theorem weight_pos
    (method : AcceleratedGradientRecurrence f L mu x0 gamma0) (k : ℕ) :
    0 < method.weight k := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      rw [method.weight_succ]
      exact mul_pos (sub_pos.mpr (method.alpha_mem_Ioo k).2) ih

/-- The curvature gap factors through the canonical estimating-sequence weight:
`γₖ - μ = λₖ (γ₀ - μ)`. -/
theorem gamma_sub_mu_eq_weight_mul_initial_gap
    (method : AcceleratedGradientRecurrence f L mu x0 gamma0) (k : ℕ) :
    method.gamma k - mu = method.weight k * (gamma0 - mu) := by
  induction k with
  | zero =>
      simpa using method.gamma_zero
  | succ k ih =>
      have hsucc :
          method.gamma (k + 1) - mu =
            (1 - method.alpha k) * (method.gamma k - mu) := by
        nlinarith [method.gamma_succ k]
      calc
        method.gamma (k + 1) - mu
            = (1 - method.alpha k) * (method.gamma k - mu) := hsucc
        _ = (1 - method.alpha k) * (method.weight k * (gamma0 - mu)) := by rw [ih]
        _ = method.weight (k + 1) * (gamma0 - mu) := by
              rw [method.weight_succ]
              ring

end AcceleratedGradientRecurrence

namespace AcceleratedGradientScheme

/-- The decrease in the objective from the interpolation point to the next iterate. -/
def descentGap (method : AcceleratedGradientScheme f L mu x0 gamma0) (k : ℕ) : ℝ :=
  f (method.y k) - f (method.x (k + 1))

/-- The objective decrease bounds the squared gradient norm at the interpolation point scaled by
`1 / (2 * L)`. -/
theorem gradient_term_le_descentGap
    (method : AcceleratedGradientScheme f L mu x0 gamma0) (k : ℕ) :
    (1 / (2 * L)) * ‖∇ f (method.y k)‖ ^ (2 : ℕ) ≤ method.descentGap k :=
  le_sub_comm.mp (method.x_succ_le k)

end AcceleratedGradientScheme

end ReasLib.Optimization

end

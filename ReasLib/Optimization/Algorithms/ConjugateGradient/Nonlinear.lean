/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import ReasLib.Optimization.LineSearch

/-!
# Nonlinear conjugate-gradient recurrences

`NonlinearConjugateGradient.Method` generates iterates and directions from
an initial point, stepsizes and coefficients. The recursion initializes the
direction at the gradient and subtracts a multiple of the current direction
from the iterate. Each stepsize minimizes the objective on the corresponding
nonnegative ray.

The module also gives predicates for sequences expressed with negative-gradient
directions, including a Fletcher–Reeves ratio of consecutive squared gradient
norms.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 1.
-/

public section

universe u

namespace NonlinearConjugateGradient

/-- The sequence `g` gives the gradient of `J` at each iterate of `f`. -/
abbrev HasGradientSequence {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H → ℝ) (f g : ℕ → H) : Prop :=
  ∀ v : ℕ, g v = gradient J (f v)

/-- The initial direction is the negative initial gradient, `p 0 = -g 0`. -/
abbrev HasInitialDirection {H : Type u}
    [AddCommGroup H]
    (g p : ℕ → H) : Prop :=
  p 0 = -g 0

/-- The initial scalar `δ 0` is the squared norm of the initial gradient `g 0`. -/
abbrev HasInitialDelta {H : Type u}
    [NormedAddCommGroup H]
    (g : ℕ → H) (δ : ℕ → ℝ) : Prop :=
  δ 0 = ‖g 0‖ ^ 2

/-- Each iterate is obtained by stepping along the successor direction:
`f (v + 1) = f v + τ v • p (v + 1)`. -/
abbrev HasSuccessorDirectionStep {H : Type u}
    [AddCommGroup H] [Module ℝ H]
    (f p : ℕ → H) (τ : ℕ → ℝ) : Prop :=
  ∀ v : ℕ, f (v + 1) = f v + τ v • p (v + 1)

/-- At each successor index, `δ (v + 1)` is the squared norm of `g (v + 1)`. -/
abbrev HasDeltaUpdate {H : Type u}
    [NormedAddCommGroup H]
    (g : ℕ → H) (δ : ℕ → ℝ) : Prop :=
  ∀ v : ℕ, δ (v + 1) = ‖g (v + 1)‖ ^ 2

/-- The Fletcher–Reeves coefficients satisfy `β v = δ (v + 1) / δ v` at every index. -/
abbrev HasFletcherReevesRatio (δ β : ℕ → ℝ) : Prop :=
  ∀ v : ℕ, β v = δ (v + 1) / δ v

/-- The successor direction satisfies `p (v + 1) = -g (v + 1) + β v • p v`. -/
abbrev HasDirectionUpdate {H : Type u}
    [AddCommGroup H] [Module ℝ H]
    (g p : ℕ → H) (β : ℕ → ℝ) : Prop :=
  ∀ v : ℕ, p (v + 1) = -g (v + 1) + β v • p v

open scoped Gradient

noncomputable section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The recursive state `(xₖ, pₖ)` generated from the initial point `x₀`, the
step-size sequence `hₖ`, and the coefficient sequence `βₖ`. -/
@[expose] def state
    (f : E → ℝ) (x0 : E) (stepSize beta : ℕ → ℝ) : ℕ → E × E
  | 0 => (x0, ∇ f x0)
  | k + 1 =>
      let previous := state f x0 stepSize beta k
      let xk := previous.1
      let pk := previous.2
      let xNext := xk - stepSize k • pk
      (xNext, ∇ f xNext - beta k • pk)

/-- The iterate sequence `xₖ` generated from `x₀`, `hₖ`, and `βₖ`. -/
abbrev iterates
    (f : E → ℝ) (x0 : E) (stepSize beta : ℕ → ℝ) : ℕ → E :=
  fun k ↦ (state f x0 stepSize beta k).1

/-- The search-direction sequence `pₖ` generated from `x₀`, `hₖ`, and `βₖ`. -/
abbrev directions
    (f : E → ℝ) (x0 : E) (stepSize beta : ℕ → ℝ) : ℕ → E :=
  fun k ↦ (state f x0 stepSize beta k).2

/-- The iterate sequence starts at the prescribed point `x0`. -/
@[simp] theorem iterates_zero
    (f : E → ℝ) (x0 : E) (stepSize beta : ℕ → ℝ) :
    iterates f x0 stepSize beta 0 = x0 :=
  rfl

/-- The initial search direction is the gradient of `f` at `x0`. -/
@[simp] theorem directions_zero
    (f : E → ℝ) (x0 : E) (stepSize beta : ℕ → ℝ) :
    directions f x0 stepSize beta 0 = ∇ f x0 :=
  rfl

/-- The next iterate subtracts the current direction scaled by `stepSize k`. -/
theorem iterates_succ
    (f : E → ℝ) (x0 : E) (stepSize beta : ℕ → ℝ) (k : ℕ) :
    iterates f x0 stepSize beta (k + 1) =
      iterates f x0 stepSize beta k -
        stepSize k • directions f x0 stepSize beta k := by
  simp only [iterates, directions, state]

/-- The next search direction is the gradient at the next iterate minus
`beta k` times the current direction. -/
theorem directions_succ
    (f : E → ℝ) (x0 : E) (stepSize beta : ℕ → ℝ) (k : ℕ) :
    directions f x0 stepSize beta (k + 1) =
      ∇ f (iterates f x0 stepSize beta (k + 1)) -
        beta k • directions f x0 stepSize beta k := by
  simp only [iterates, directions, state]

/-- A nonlinear conjugate-gradient method for minimizing `f` is determined by an
initial point `x₀`, step sizes `hₖ`, and coefficients `βₖ` such that `f` is differentiable at
every derived iterate, each `hₖ` minimizes the line-search objective over all `h ≥ 0`, and the
iterate and search-direction sequences are the canonical recursive ones generated from `x₀`, `hₖ`,
and `βₖ`. -/
structure Method (f : E → ℝ) (x0 : E) where
  stepSize : ℕ → ℝ
  beta : ℕ → ℝ
  differentiableAt : ∀ k : ℕ,
    DifferentiableAt ℝ f (iterates f x0 stepSize beta k)
  lineSearch :
    SatisfiesExactLineSearchAlong
      f
      (iterates f x0 stepSize beta)
      (directions f x0 stepSize beta)
      stepSize

namespace Method

variable {f : E → ℝ} {x0 : E}

/-- Construct a nonlinear conjugate-gradient method from step sizes and coefficients when `f`
is differentiable at every generated iterate and each step size gives an exact line search
along the ray from that iterate in the negative of its generated search direction. -/
def ofExactLineSearch (stepSize beta : ℕ → ℝ)
    (hdiff : ∀ k : ℕ, DifferentiableAt ℝ f (iterates f x0 stepSize beta k))
    (hexact : ∀ k : ℕ, LineSearch.IsExact f (iterates f x0 stepSize beta k)
      (-(directions f x0 stepSize beta k)) (stepSize k)) : Method f x0 where
  stepSize := stepSize
  beta := beta
  differentiableAt := hdiff
  lineSearch := SatisfiesExactLineSearchAlong.iff_forall_isExact.mpr hexact

/-- The search-direction sequence generated by the recursive nonlinear conjugate-gradient state. -/
abbrev p (method : Method f x0) : ℕ → E :=
  directions f x0 method.stepSize method.beta

/-- The trajectory of iterates generated by the method’s step sizes and coefficients. -/
@[expose] def x (method : Method f x0) : ℕ → E :=
  iterates f x0 method.stepSize method.beta

/-- The zeroth iterate of a nonlinear conjugate-gradient method is the prescribed initial point
`x₀`. -/
@[simp] theorem x_zero (method : Method f x0) :
    method.x 0 = x0 :=
  rfl

/-- The initial search direction is the gradient at the initial point. -/
@[simp] theorem p_zero (method : Method f x0) :
    method.p 0 = ∇ f (method.x 0) := by
  simp only [p, directions_zero, x_zero]

/-- The objective is differentiable at every iterate of the method. -/
theorem differentiableAt_iterate
    (method : Method f x0) (k : ℕ) :
    DifferentiableAt ℝ f (method.x k) :=
  method.differentiableAt k

/-- The iterate sequence satisfies the nonlinear conjugate-gradient update recursion. -/
theorem x_succ (method : Method f x0) (k : ℕ) :
    method.x (k + 1) = method.x k - method.stepSize k • method.p k := by
  simpa only [x, p] using
    iterates_succ f x0 method.stepSize method.beta k

/-- The search directions satisfy the nonlinear conjugate-gradient recursion. -/
theorem p_succ (method : Method f x0) (k : ℕ) :
    method.p (k + 1) = ∇ f (method.x (k + 1)) - method.beta k • method.p k := by
  simpa only [x, p] using
    directions_succ f x0 method.stepSize method.beta k

/-- Each step size is nonnegative because it belongs to the exact line-search feasible set
`[0, ∞)`. -/
theorem lineSearch_nonneg
    (method : Method f x0) (k : ℕ) :
    method.stepSize k ∈ Set.Ici (0 : ℝ) :=
  method.lineSearch.nonneg k

/-- Each step size minimizes the line-search objective along the current search direction over
`h ≥ 0`. -/
theorem lineSearch_isMinOn
    (method : Method f x0) (k : ℕ) :
    IsMinOn
      (fun h : ℝ ↦ f (method.x k - h • method.p k))
      (Set.Ici (0 : ℝ))
      (method.stepSize k) :=
  method.lineSearch.isMinOn k

end Method

end

end NonlinearConjugateGradient

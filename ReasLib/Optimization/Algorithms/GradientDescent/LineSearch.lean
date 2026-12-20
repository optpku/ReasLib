/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LineSearch
public import ReasLib.Optimization.Algorithms.GradientDescent.Iteration

/-!
# Exact line search for gradient descent

A schedule satisfies exact line search if the objective is differentiable
at every iterate and each step size minimizes the objective along
the nonnegative ray in the negative gradient direction. The interface
provides the gradient certificate, nonnegativity of the selected step,
and its optimality on the ray.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 1.
-/

public section

universe u

open scoped Gradient

namespace GradientDescent

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A step-size schedule satisfies exact line search for gradient descent started at `x0` when
`f` is differentiable at every iterate `x k` and each `stepSize k` is a nonnegative minimizer
of `h ↦ f (x k - h • ∇ f (x k))` on `[0, ∞)`. Differentiability certifies the gradient
used to form the antigradient ray. -/
@[expose] def IsExactLineSearch (f : E → ℝ) (stepSize : ℕ → ℝ) (x0 : E) : Prop :=
  let x := gradient_method f stepSize x0
  (∀ k : ℕ, DifferentiableAt ℝ f (x k)) ∧
    SatisfiesExactLineSearchAlong f x (fun k ↦ ∇ f (x k)) stepSize

namespace IsExactLineSearch

variable {f : E → ℝ} {stepSize : ℕ → ℝ} {x0 : E}

/-- Along an exact-line-search gradient trajectory, the objective is differentiable at every
iterate. -/
theorem differentiableAt
    (hexact : IsExactLineSearch f stepSize x0) (k : ℕ) :
    DifferentiableAt ℝ f (gradient_method f stepSize x0 k) :=
  hexact.1 k

/-- Along an exact-line-search gradient trajectory, `∇ f` is the genuine gradient of `f`
at every iterate. -/
theorem hasGradientAt
    (hexact : IsExactLineSearch f stepSize x0) (k : ℕ) :
    HasGradientAt f (∇ f (gradient_method f stepSize x0 k)) (gradient_method f stepSize x0 k) :=
  (hexact.differentiableAt k).hasGradientAt

/-- An exact-line-search gradient schedule minimizes along the antigradient ray at every
iterate of the gradient method, with each chosen step in the feasible ray. -/
theorem along
    (hexact : IsExactLineSearch f stepSize x0) :
    SatisfiesExactLineSearchAlong
      f
      (gradient_method f stepSize x0)
      (fun k ↦ ∇ f (gradient_method f stepSize x0 k))
      stepSize :=
  hexact.2

/-- Every exact line-search step size for gradient descent is nonnegative. -/
theorem nonneg
    (hexact : IsExactLineSearch f stepSize x0) (k : ℕ) :
    stepSize k ∈ Set.Ici (0 : ℝ) :=
  hexact.along.nonneg k

/-- Every exact line-search step size for gradient descent minimizes the antigradient
line-search objective over `h ≥ 0`. -/
theorem isMinOn
    (hexact : IsExactLineSearch f stepSize x0) (k : ℕ) :
    IsMinOn
      (fun h : ℝ ↦
        f (gradient_method f stepSize x0 k - h • ∇ f (gradient_method f stepSize x0 k)))
      (Set.Ici (0 : ℝ))
      (stepSize k) :=
  hexact.along.isMinOn k

end IsExactLineSearch

end GradientDescent

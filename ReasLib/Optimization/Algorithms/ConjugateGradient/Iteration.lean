/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Conjugate-gradient iteration for quadratics

For a quadratic with symmetric positive-definite matrix `A`, the state stores the
approximate minimizer, its gradient, and the search direction. The iteration starts
in the negative gradient direction. Each step divides the squared gradient norm by
the curvature along the search direction, updates the gradient using the matrix
image of that direction, and forms the next direction by the Fletcher–Reeves recurrence.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 3.
-/

public section

noncomputable section

namespace ConjugateGradient

universe u

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- A conjugate-gradient state stores the current approximate solution, gradient,
and search direction. -/
structure State (n : Type u) [Fintype n] [DecidableEq n] where
  solution : EuclideanSpace ℝ n
  gradient : EuclideanSpace ℝ n
  direction : EuclideanSpace ℝ n

namespace State

/-- Form a conjugate-gradient state from a solution and gradient, using the
negative gradient as the search direction. -/
@[expose]
def ofGradient (solution gradient : EuclideanSpace ℝ n) : State n where
  solution := solution
  gradient := gradient
  direction := -gradient

end State

/-- The coefficient `δᵥ` is the squared Euclidean norm of the current gradient. -/
@[expose] def delta (state : State n) : ℝ :=
  ‖state.gradient‖ ^ 2

/-- The vector `hᵥ` is the image of the current search direction under `A`. -/
@[expose] def appliedDirection (A : Matrix n n ℝ) (state : State n) : EuclideanSpace ℝ n :=
  A.toEuclideanLin state.direction

/-- Applying the matrix to the current search direction computes `appliedDirection`. -/
@[simp] theorem appliedDirection_eq
    (A : Matrix n n ℝ) (state : State n) :
    appliedDirection A state = A.toEuclideanLin state.direction := rfl

/-- The step size `τᵥ = δᵥ / ⟪pᵥ, hᵥ⟫` divides the squared gradient norm
by the real inner product of the search direction with its matrix image. -/
@[expose] def stepSize (A : Matrix n n ℝ) (state : State n) : ℝ :=
  delta state / inner ℝ state.direction (appliedDirection A state)

/-- The step size is the squared gradient norm divided by the inner product
of the search direction with its matrix image. -/
@[simp] theorem stepSize_eq
    (A : Matrix n n ℝ) (state : State n) :
    stepSize A state = delta state / inner ℝ state.direction (appliedDirection A state) := rfl

/-- The updated solution `fᵥ₊₁ = fᵥ + τᵥ pᵥ` takes a step along the search direction. -/
@[expose] def nextSolution (A : Matrix n n ℝ) (state : State n) : EuclideanSpace ℝ n :=
  state.solution + stepSize A state • state.direction

/-- The solution increment is the step size times the current search direction. -/
@[simp] theorem nextSolution_eq
    (A : Matrix n n ℝ) (state : State n) :
    nextSolution A state = state.solution + stepSize A state • state.direction := rfl

/-- The updated gradient `gᵥ₊₁ = gᵥ + τᵥ hᵥ` uses the matrix image of the search direction. -/
@[expose] def nextGradient (A : Matrix n n ℝ) (state : State n) : EuclideanSpace ℝ n :=
  state.gradient + stepSize A state • appliedDirection A state

/-- The gradient increment is the step size times the matrix image of the search direction. -/
@[simp] theorem nextGradient_eq
    (A : Matrix n n ℝ) (state : State n) :
    nextGradient A state = state.gradient + stepSize A state • appliedDirection A state := rfl

/-- The Fletcher–Reeves coefficient `βᵥ = δᵥ₊₁ / δᵥ` is the ratio of the updated
squared gradient norm to the current squared gradient norm. -/
@[expose] def beta (A : Matrix n n ℝ) (state : State n) : ℝ :=
  ‖nextGradient A state‖ ^ 2 / delta state

/-- The Fletcher–Reeves coefficient is the squared norm of the updated gradient
divided by the squared norm of the current gradient. -/
@[simp] theorem beta_eq
    (A : Matrix n n ℝ) (state : State n) :
    beta A state = ‖nextGradient A state‖ ^ 2 / delta state := rfl

/-- The updated search direction is `pᵥ₊₁ = -gᵥ₊₁ + βᵥ pᵥ`. -/
@[expose] def nextDirection (A : Matrix n n ℝ) (state : State n) : EuclideanSpace ℝ n :=
  -nextGradient A state + beta A state • state.direction

/-- The new search direction adds the previous direction scaled by the
Fletcher–Reeves coefficient to the negative updated gradient. -/
@[simp] theorem nextDirection_eq
    (A : Matrix n n ℝ) (state : State n) :
    nextDirection A state = -nextGradient A state + beta A state • state.direction := rfl

/-- The initial state has solution `f₀`, gradient `A.toEuclideanLin f₀ + b`,
and search direction `-(A.toEuclideanLin f₀ + b)`. -/
@[expose] def init (A : Matrix n n ℝ) (b f0 : EuclideanSpace ℝ n) : State n :=
  State.ofGradient f0 (A.toEuclideanLin f0 + b)

/-- The coefficient `delta` equals the squared Euclidean norm of the stored gradient. -/
@[simp] theorem delta_eq (state : State n) :
    delta state = ‖state.gradient‖ ^ 2 := rfl

/-- One conjugate-gradient step updates the solution, gradient, and search direction. -/
@[expose] def step (A : Matrix n n ℝ) (state : State n) : State n :=
  { solution := nextSolution A state
    gradient := nextGradient A state
    direction := nextDirection A state }

/-- The conjugate-gradient state sequence for a real square matrix `A` and a linear
term `b` starts at `f0` with gradient `A.toEuclideanLin f0 + b` and its negative
as the search direction. Each successor state is obtained by one conjugate-gradient step. -/
@[expose] def iterates (A : Matrix n n ℝ) (b f0 : EuclideanSpace ℝ n) : ℕ → State n
  | 0 => init A b f0
  | v + 1 => step A (iterates A b f0 v)

/-- The zeroth conjugate-gradient state is the initial state. -/
@[simp] theorem iterates_zero
    (A : Matrix n n ℝ) (b f0 : EuclideanSpace ℝ n) :
    iterates A b f0 0 = init A b f0 := rfl

/-- The successor conjugate-gradient state is obtained by one application of
`step`. -/
@[simp] theorem iterates_succ
    (A : Matrix n n ℝ) (b f0 : EuclideanSpace ℝ n) (v : ℕ) :
    iterates A b f0 (v + 1) = step A (iterates A b f0 v) := rfl

/-- The initial state stores the initial solution. -/
@[simp] theorem init_solution
    (A : Matrix n n ℝ) (b f0 : EuclideanSpace ℝ n) :
    (init A b f0).solution = f0 := rfl

/-- The initial state stores the initial gradient. -/
@[simp] theorem init_gradient
    (A : Matrix n n ℝ) (b f0 : EuclideanSpace ℝ n) :
    (init A b f0).gradient = A.toEuclideanLin f0 + b := rfl

/-- The initial state stores the negative initial gradient as its search
direction. -/
@[simp] theorem init_direction
    (A : Matrix n n ℝ) (b f0 : EuclideanSpace ℝ n) :
    (init A b f0).direction = -(A.toEuclideanLin f0 + b) := rfl

/-- Stepping updates the stored solution by `nextSolution`. -/
@[simp] theorem step_solution
    (A : Matrix n n ℝ) (state : State n) :
    (step A state).solution = nextSolution A state := rfl

/-- Stepping updates the stored gradient by `nextGradient`. -/
@[simp] theorem step_gradient
    (A : Matrix n n ℝ) (state : State n) :
    (step A state).gradient = nextGradient A state := rfl

/-- Stepping updates the stored direction by `nextDirection`. -/
@[simp] theorem step_direction
    (A : Matrix n n ℝ) (state : State n) :
    (step A state).direction = nextDirection A state := rfl

end ConjugateGradient

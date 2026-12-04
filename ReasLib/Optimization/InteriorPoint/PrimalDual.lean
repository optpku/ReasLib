module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul

/-!
# Primal-dual states and Newton directions

The state of a primal-dual interior-point method consists of a primal vector,
a multiplier vector, and a slack vector. For primal and slack vectors `x` and
`s`, the average complementarity is `μ = xᵀ s / n`, and the centering
correction in coordinate `i` is `σ μ - xᵢ sᵢ`. The module also defines
scaling a Newton direction and taking a step along it in all three blocks.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 9.
-/

public section

noncomputable section

namespace PrimalDual

/-- A primal-dual-slack state `(x, λ, s)` with primal variable, multiplier, and slack. -/
structure State (n m : ℕ) where
  x : EuclideanSpace ℝ (Fin n)
  lam : EuclideanSpace ℝ (Fin m)
  s : EuclideanSpace ℝ (Fin n)

/-- A Newton search direction `(Δx, Δλ, Δs)` for a primal-dual state. -/
structure Direction (n m : ℕ) where
  dx : EuclideanSpace ℝ (Fin n)
  dlam : EuclideanSpace ℝ (Fin m)
  ds : EuclideanSpace ℝ (Fin n)

namespace State

variable {n m : ℕ}

/-- The complementarity average `μ = xᵀ s / n` attached to a primal-dual state. -/
@[expose] def complementarityAverage (z : State n m) : ℝ :=
  dotProduct z.x z.s / (n : ℝ)

/-- The coordinatewise complementarity right-hand side
`-x_i s_i + σ * (xᵀ s / n)`. -/
@[expose] def complementarityCorrection (z : State n m) (sigma : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm
    (fun i ↦ -z.x i * z.s i + sigma * z.complementarityAverage)

/-- The update `(x, λ, s) + α (Δx, Δλ, Δs)`. -/
@[expose]
def updated
    (z : State n m) (alpha : ℝ) (d : Direction n m) :
    State n m where
  x := z.x + alpha • d.dx
  lam := z.lam + alpha • d.dlam
  s := z.s + alpha • d.ds

end State

namespace Direction

/-- Multiply the primal, multiplier, and slack increments of a Newton direction by the same
real scalar. -/
def scaled {n m : ℕ} (d : Direction n m) (alpha : ℝ) : Direction n m where
  dx := alpha • d.dx
  dlam := alpha • d.dlam
  ds := alpha • d.ds

end Direction

end PrimalDual

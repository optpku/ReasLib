module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

public import Mathlib.Order.Interval.Set.Defs
public import ReasLib.Analysis.Order.PositiveOrthant.Euclidean
public import ReasLib.Optimization.InteriorPoint.PrimalDual
public import ReasLib.Optimization.Problems.StandardFormQuadratic

/-!
# Primal-dual interior-point runs for convex quadratic programs

Strict feasibility combines the primal and dual equations with positive
primal and slack coordinates. The Newton system linearizes these equations,
including the Hessian action on the primal direction in the dual equation,
and imposes a centered complementarity correction.

A run records the centering parameters, Newton directions, and step lengths
for affine updates that retain strict positivity. Its complementarity
average is the primal-slack dot product divided by the dimension.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 9.
-/

public section

noncomputable section

namespace QuadraticProgramming

variable {n m : ℕ}

namespace StandardForm

/-- The strictly feasible set of `P` consists of the states `(x, y, z)` satisfying the primal
equations `A x = b`, the dual equations `Aᵀ y + z = Q x + c`, and strict positivity of `x`
and `z`. The state fields `lam` and `s` hold `y` and `z` respectively. -/
@[expose] def strictlyFeasibleSet (P : StandardForm n m) : Set (PrimalDual.State n m) :=
  {w |
    P.A.mulVec w.x = P.b ∧
      P.A.transpose.mulVec w.lam + w.s = P.Q.mulVec w.x + P.c ∧
      EuclideanSpace.IsStrictlyPositive w.x ∧
      EuclideanSpace.IsStrictlyPositive w.s}

/-- Membership in `P.strictlyFeasibleSet` is exactly strict primal-dual feasibility for the
convex quadratic program `P`. -/
@[simp] theorem mem_strictlyFeasibleSet_iff
    (P : StandardForm n m) (w : PrimalDual.State n m) :
    w ∈ P.strictlyFeasibleSet ↔
      P.A.mulVec w.x = P.b ∧
        P.A.transpose.mulVec w.lam + w.s = P.Q.mulVec w.x + P.c ∧
        EuclideanSpace.IsStrictlyPositive w.x ∧
        EuclideanSpace.IsStrictlyPositive w.s :=
  Iff.rfl

/-- `P.solvesPrimalDualNewtonSystem w σ d` holds when `d` satisfies the linearized
primal equation, the linearized dual equation with Hessian term `Q Δx`, and the
coordinatewise perturbed complementarity equation at `w` with centering parameter `σ`. -/
@[expose] def solvesPrimalDualNewtonSystem
    (P : StandardForm n m) (w : PrimalDual.State n m) (sigma : ℝ)
    (d : PrimalDual.Direction n m) : Prop :=
  P.A.transpose.mulVec d.dlam + d.ds = P.Q.mulVec d.dx ∧
    P.A.mulVec d.dx = 0 ∧
    ∀ i : Fin n, w.s i * d.dx i + w.x i * d.ds i = w.complementarityCorrection sigma i

/-- Unfolding `P.solvesPrimalDualNewtonSystem w σ d` gives the three block equations of the
primal-dual Newton system for the convex quadratic program `P`. -/
@[simp] theorem solvesPrimalDualNewtonSystem_iff
    (P : StandardForm n m) (w : PrimalDual.State n m) (sigma : ℝ)
    (d : PrimalDual.Direction n m) :
    P.solvesPrimalDualNewtonSystem w sigma d ↔
      P.A.transpose.mulVec d.dlam + d.ds = P.Q.mulVec d.dx ∧
        P.A.mulVec d.dx = 0 ∧
        (∀ i : Fin n,
          w.s i * d.dx i + w.x i * d.ds i = w.complementarityCorrection sigma i) :=
  Iff.rfl

end StandardForm

/-- A primal-dual interior-point run for a convex quadratic program `P` uses the Hessian
term `Q Δx` in the dual linearization. The sequence `state k`
represents `(xᵏ, yᵏ, zᵏ)`, `direction k` represents `(Δxᵏ, Δyᵏ, Δzᵏ)`, `sigma k ∈ [0, 1]` is
the centering parameter `σ_k`, and `alpha k` is the step length. The initial state is strictly
feasible, each direction solves the convex-quadratic primal-dual Newton system, and the next
iterate is updated by `(x, y, z) ↦ (x, y, z) + α (Δx, Δy, Δz)` with `x` and `z` staying
strictly positive. -/
structure PrimalDualRun (P : StandardForm n m) where
  state : ℕ → PrimalDual.State n m
  direction : ℕ → PrimalDual.Direction n m
  sigma : ℕ → ℝ
  alpha : ℕ → ℝ
  initial_mem : state 0 ∈ P.strictlyFeasibleSet
  sigma_mem_Icc : ∀ k : ℕ, sigma k ∈ Set.Icc (0 : ℝ) 1
  newton_system :
    ∀ k : ℕ, P.solvesPrimalDualNewtonSystem (state k) (sigma k) (direction k)
  update :
    ∀ k : ℕ, state (k + 1) = (state k).updated (alpha k) (direction k)
  next_strictPos :
    ∀ k : ℕ,
      EuclideanSpace.IsStrictlyPositive (state (k + 1)).x ∧
        EuclideanSpace.IsStrictlyPositive (state (k + 1)).s

namespace PrimalDualRun

/-- The state sequence of a convex-quadratic primal-dual interior-point run, indexed by the
iteration number. -/
@[expose] def stateSequence
    {P : StandardForm n m}
    (F : PrimalDualRun P) : ℕ → PrimalDual.State n m :=
  F.state

/-- The quantity `μ_k` is the complementarity average of the current primal-dual-slack state. -/
@[expose] def mu
    {P : StandardForm n m}
    (F : PrimalDualRun P) (k : ℕ) : ℝ :=
  (F.state k).complementarityAverage

/-- The framework quantity `μ_k` is definitionally the complementarity average
`(state k).xᵀ (state k).z / n`. -/
@[simp] theorem mu_eq
    {P : StandardForm n m}
    (F : PrimalDualRun P) (k : ℕ) :
    F.mu k = (F.state k).complementarityAverage :=
  rfl

/-- Evaluating the state sequence at `k` returns the convex-quadratic run's state at
iteration `k`. -/
@[simp] theorem stateSequence_apply
    {P : StandardForm n m}
    (F : PrimalDualRun P) (k : ℕ) :
    F.stateSequence k = F.state k :=
  rfl

/-- A run starts at a strictly feasible state. At each iteration its centering parameter
is in `[0, 1]`, its `μ_k` is the current complementarity average, and its direction solves
the quadratic Newton system. The affine update gives the next state with strictly positive
primal and slack coordinates. -/
theorem spec
    {P : StandardForm n m}
    (F : PrimalDualRun P) :
    F.state 0 ∈ P.strictlyFeasibleSet ∧
      (∀ k : ℕ, F.sigma k ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k : ℕ, F.mu k = (F.state k).complementarityAverage) ∧
      (∀ k : ℕ, P.solvesPrimalDualNewtonSystem (F.state k) (F.sigma k) (F.direction k)) ∧
      (∀ k : ℕ, F.state (k + 1) = (F.state k).updated (F.alpha k) (F.direction k)) ∧
      (∀ k : ℕ,
        EuclideanSpace.IsStrictlyPositive (F.state (k + 1)).x ∧
          EuclideanSpace.IsStrictlyPositive (F.state (k + 1)).s) := by
  exact ⟨F.initial_mem, F.sigma_mem_Icc, fun k ↦ F.mu_eq k, F.newton_system, F.update,
    F.next_strictPos⟩

end PrimalDualRun

end QuadraticProgramming

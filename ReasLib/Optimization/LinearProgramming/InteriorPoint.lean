module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Interval.Set.Defs
public import ReasLib.Analysis.Order.PositiveOrthant.Euclidean
public import ReasLib.Optimization.InteriorPoint.PrimalDual

/-!
# Primal–dual interior-point runs for linear programming

A strictly feasible state satisfies the primal and dual affine equations and
has positive primal coordinates and dual slacks. The primal–dual Newton system
preserves the affine equations to first order and corrects each complementarity
product toward the centering parameter times the mean complementarity.
`PrimalDualRun` records strictly feasible initialization, Newton directions,
and affine updates with positive primal coordinates and slacks.
-/

public section

noncomputable section

namespace LinearProgramming

variable {n m : ℕ}

/-- The strictly feasible set `𝓕ᵒ` consists of the triples `(x, λ, s)` satisfying
`A.mulVec x = b`, `A.transpose.mulVec λ + s = c`, and strict positivity of `x` and `s`. -/
@[expose] def strictlyFeasibleSet
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) :
    Set (PrimalDual.State n m) :=
  {z |
    A.mulVec z.x = b ∧
      A.transpose.mulVec z.lam + z.s = c ∧
      EuclideanSpace.IsStrictlyPositive z.x ∧
      EuclideanSpace.IsStrictlyPositive z.s}

/-- Membership in `strictlyFeasibleSet A b c` is exactly the affine primal-dual feasibility
conditions together with strict positivity of `x` and `s`. -/
@[simp] theorem mem_strictlyFeasibleSet_iff
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n))
    (z : PrimalDual.State n m) :
    z ∈ strictlyFeasibleSet A b c ↔
      A.mulVec z.x = b ∧
        A.transpose.mulVec z.lam + z.s = c ∧
        EuclideanSpace.IsStrictlyPositive z.x ∧
        EuclideanSpace.IsStrictlyPositive z.s :=
  Iff.rfl

/-- `SolvesPrimalDualNewtonSystem A z σ d` is the coordinate form of the linear system
`[0, Aᵀ, I; A, 0, 0; S, 0, X] [Δx; Δλ; Δs] = [0; 0; -X S e + σ μ e]`
at the current state `z = (x, λ, s)`. -/
@[expose] def SolvesPrimalDualNewtonSystem
    (A : Matrix (Fin m) (Fin n) ℝ) (z : PrimalDual.State n m) (sigma : ℝ)
    (d : PrimalDual.Direction n m) : Prop :=
  A.transpose.mulVec d.dlam + d.ds = 0 ∧
    A.mulVec d.dx = 0 ∧
    ∀ i : Fin n, z.s i * d.dx i + z.x i * d.ds i = z.complementarityCorrection sigma i

/-- Unfolding `SolvesPrimalDualNewtonSystem` gives the three block equations of the Newton
system. -/
@[simp] theorem solvesPrimalDualNewtonSystem_iff
    (A : Matrix (Fin m) (Fin n) ℝ) (z : PrimalDual.State n m) (sigma : ℝ)
    (d : PrimalDual.Direction n m) :
    SolvesPrimalDualNewtonSystem A z sigma d ↔
      A.transpose.mulVec d.dlam + d.ds = 0 ∧
        A.mulVec d.dx = 0 ∧
        (∀ i : Fin n,
          z.s i * d.dx i + z.x i * d.ds i = z.complementarityCorrection sigma i) :=
  Iff.rfl

/-- A primal-dual interior-point run for the equality-form linear programming data
`(A, b, c)`. The sequence `state k` represents `(xᵏ, λᵏ, sᵏ)`, `direction k` represents
`(Δxᵏ, Δλᵏ, Δsᵏ)`, `sigma k ∈ [0, 1]` is the centering parameter `σ_k`, and
`μ_k = (state k).xᵀ (state k).s / n` is attached definitionally to the current state. The
initial state lies in `𝓕ᵒ`, each direction solves the Newton system with right-hand side
`-Xᵏ Sᵏ e + σ_k μ_k e`, and the next iterate is updated by
`(xᵏ⁺¹, λᵏ⁺¹, sᵏ⁺¹) = (xᵏ, λᵏ, sᵏ) + α_k (Δxᵏ, Δλᵏ, Δsᵏ)` with `xᵏ⁺¹` and `sᵏ⁺¹`
remaining strictly positive. -/
structure PrimalDualRun
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) where
  state : ℕ → PrimalDual.State n m
  direction : ℕ → PrimalDual.Direction n m
  sigma : ℕ → ℝ
  alpha : ℕ → ℝ
  initial_mem : state 0 ∈ strictlyFeasibleSet A b c
  sigma_mem_Icc : ∀ k : ℕ, sigma k ∈ Set.Icc (0 : ℝ) 1
  newton_system :
    ∀ k : ℕ, SolvesPrimalDualNewtonSystem A (state k) (sigma k) (direction k)
  update :
    ∀ k : ℕ, state (k + 1) = (state k).updated (alpha k) (direction k)
  next_strictPos :
    ∀ k : ℕ,
      EuclideanSpace.IsStrictlyPositive (state (k + 1)).x ∧
        EuclideanSpace.IsStrictlyPositive (state (k + 1)).s

namespace PrimalDualRun

/-- The state sequence of a primal-dual run, indexed by the iteration number. -/
@[expose]
def stateSequence
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)} (F : PrimalDualRun A b c) : ℕ → PrimalDual.State n m :=
  F.state

/-- The quantity `μ_k` is the complementarity average of the current
primal-dual state. -/
@[expose] def mu
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)}
    (F : PrimalDualRun A b c) (k : ℕ) : ℝ :=
  (F.state k).complementarityAverage

/-- The run quantity `μ_k` is definitionally the complementarity average
`(state k).xᵀ (state k).s / n`. -/
@[simp] theorem mu_eq
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)}
    (F : PrimalDualRun A b c) (k : ℕ) :
    F.mu k = (F.state k).complementarityAverage :=
  rfl

/-- Evaluating the state sequence of a primal-dual run at `k` returns the state at iteration `k`. -/
@[simp] theorem stateSequence_apply
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)}
    (F : PrimalDualRun A b c) (k : ℕ) :
    F.stateSequence k = F.state k :=
  rfl

/-- A primal-dual run satisfies the following iteration laws:
strict-feasible initialization, `σ_k ∈ [0, 1]`, `μ_k = xᵏᵀ sᵏ / n`, the Newton-system solve,
the affine update, and strict positivity of `xᵏ⁺¹` and `sᵏ⁺¹`. -/
theorem spec
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)}
    (F : PrimalDualRun A b c) :
    F.state 0 ∈ strictlyFeasibleSet A b c ∧
      (∀ k : ℕ, F.sigma k ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k : ℕ, F.mu k = (F.state k).complementarityAverage) ∧
      (∀ k : ℕ, SolvesPrimalDualNewtonSystem A (F.state k) (F.sigma k) (F.direction k)) ∧
      (∀ k : ℕ, F.state (k + 1) = (F.state k).updated (F.alpha k) (F.direction k)) ∧
      (∀ k : ℕ,
        EuclideanSpace.IsStrictlyPositive (F.state (k + 1)).x ∧
          EuclideanSpace.IsStrictlyPositive (F.state (k + 1)).s) := by
  exact ⟨F.initial_mem, F.sigma_mem_Icc, fun k ↦ F.mu_eq k, F.newton_system, F.update,
    F.next_strictPos⟩

end PrimalDualRun

end LinearProgramming

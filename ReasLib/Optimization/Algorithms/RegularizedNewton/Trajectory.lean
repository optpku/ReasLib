/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith

/-!
# Relaxed regularized Newton trajectories

A trajectory records iterates `x_k` and regularization parameters `M_k` for a
parameterized trial map `T_M`. Each update is `x_{k+1} = T_{M_k}(x_k)` with
`0 < M_k ≤ 2L`. The iteration can be evaluated as its iterate sequence, and
the interval bounds imply positivity of the scale `L`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization* (2004), Chapter 4.
-/

@[expose] public section

universe u

variable {X : Type u}

/-- The iterate and regularization sequences of a relaxed regularized Newton trajectory.
For each natural index `k`, the parameter `M_k` lies in `(0, 2L]` and the next iterate
is `T_{M_k}(x_k)`. -/
structure RegularizedNewton.TrajectoryData (stepMap : ℝ → X → X) (L : ℝ) : Type u where
  /-- The iterate sequence `x₀, x₁, x₂, ...`. -/
  x : ℕ → X
  /-- The regularization parameters `M₀, M₁, M₂, ...`. -/
  regularization : ℕ → ℝ
  /-- Every parameter `M_k` lies in the admissible interval `(0, 2L]`. -/
  regularization_mem_Ioc (k : ℕ) : regularization k ∈ Set.Ioc 0 (2 * L)
  /-- The next iterate is obtained by applying `T_{M_k}` to the current iterate `x_k`. -/
  x_succ (k : ℕ) : x (k + 1) = stepMap (regularization k) (x k)

/-- A relaxed regularized Newton iteration for a trial map `T_M` and scale `L` consists of
iterates `x_k` and regularization parameters `M_k`. At each natural index, `M_k ∈ (0, 2L]` and
`x_{k+1} = T_{M_k}(x_k)`. The interval bounds imply `L > 0`. -/
def RelaxedRegularizedNewtonIteration (stepMap : ℝ → X → X) (L : ℝ) : Type u :=
  RegularizedNewton.TrajectoryData stepMap L

/-- Regard trajectory data as a callable relaxed regularized Newton iteration with the same
iterates, regularization parameters, and laws. -/
def RegularizedNewton.TrajectoryData.toTrajectory {stepMap : ℝ → X → X} {L : ℝ}
    (data : RegularizedNewton.TrajectoryData stepMap L) :
    RelaxedRegularizedNewtonIteration stepMap L :=
  data

namespace RelaxedRegularizedNewtonIteration

variable {stepMap : ℝ → X → X} {L : ℝ}

/-- Construct a relaxed regularized Newton iteration from its two sequences, the interval
bound on each regularization parameter, and the successor equation for each iterate. -/
def mk (x : ℕ → X) (regularization : ℕ → ℝ)
    (regularization_mem_Ioc : ∀ k : ℕ, regularization k ∈ Set.Ioc 0 (2 * L))
    (x_succ : ∀ k : ℕ, x (k + 1) = stepMap (regularization k) (x k)) :
    RelaxedRegularizedNewtonIteration stepMap L :=
  (RegularizedNewton.TrajectoryData.mk x regularization regularization_mem_Ioc x_succ).toTrajectory

/-- The iterate sequence `x₀, x₁, x₂, ...`. -/
def x (method : RelaxedRegularizedNewtonIteration stepMap L) : ℕ → X :=
  RegularizedNewton.TrajectoryData.x method

/-- The regularization parameters `M₀, M₁, M₂, ...`. -/
def regularization (method : RelaxedRegularizedNewtonIteration stepMap L) : ℕ → ℝ :=
  RegularizedNewton.TrajectoryData.regularization method

/-- Every parameter `M_k` lies in the admissible interval `(0, 2L]`. -/
theorem regularization_mem_Ioc
    (method : RelaxedRegularizedNewtonIteration stepMap L) (k : ℕ) :
    method.regularization k ∈ Set.Ioc 0 (2 * L) :=
  RegularizedNewton.TrajectoryData.regularization_mem_Ioc method k

/-- The next iterate is obtained by applying `T_{M_k}` to the current iterate `x_k`. -/
theorem x_succ (method : RelaxedRegularizedNewtonIteration stepMap L) (k : ℕ) :
    method.x (k + 1) = stepMap (method.regularization k) (method.x k) :=
  RegularizedNewton.TrajectoryData.x_succ method k

/-- A relaxed regularized Newton iteration can be evaluated as its iterate sequence `x_k`. -/
instance instCoeFun : CoeFun (RelaxedRegularizedNewtonIteration stepMap L) (fun _ ↦ ℕ → X) where
  coe := x

/-- Every regularization parameter in a relaxed regularized Newton iteration is positive. -/
theorem regularization_pos
    (method : RelaxedRegularizedNewtonIteration stepMap L) (k : ℕ) :
    0 < method.regularization k :=
  (method.regularization_mem_Ioc k).1

/-- Every regularization parameter in a relaxed regularized Newton iteration is bounded above by
`2L`. -/
theorem regularization_le_two_mul_L
    (method : RelaxedRegularizedNewtonIteration stepMap L) (k : ℕ) :
    method.regularization k ≤ 2 * L :=
  (method.regularization_mem_Ioc k).2

/-- The regularization scale `L` is positive. -/
theorem L_pos
    (method : RelaxedRegularizedNewtonIteration stepMap L) :
    0 < L := by
  have h0 : 0 < method.regularization 0 :=
    method.regularization_pos 0
  have hL : method.regularization 0 ≤ 2 * L :=
    method.regularization_le_two_mul_L 0
  linarith

end RelaxedRegularizedNewtonIteration

end

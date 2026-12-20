/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Order.Filter.Extr
public import ReasLib.Analysis.Convex.EuclideanSubdifferential
public import ReasLib.Topology.Instances.EReal.Function

/-!
# Mirror-descent iteration for real-valued objectives

At a feasible point `x`, the update minimizes the real-valued function
`y ↦ ⟪t • g - ∇ ω x, y⟫ + ω y` over the feasible set, where `g` is a
chosen subgradient of the objective and `ω` is the mirror potential.
The trajectory predicate records feasibility, membership in the mirror
subdifferential domain, and the subgradient, positive step size, and
minimization conditions for each step.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 9
-/

@[expose] public section

universe u

open scoped Gradient

namespace ReasLib.Optimization.Algorithms.MirrorDescent

noncomputable section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The one-step mirror-descent objective obtained by linearizing a real-valued objective with a
chosen subgradient and adding the mirror map. -/
def mirror_descent_update_objective (ω : E → ℝ) (x g : E) (t : ℝ) : E → ℝ :=
  fun y ↦ inner ℝ (t • g - ∇ ω x) y + ω y

/-- Evaluation of the one-step mirror-descent objective at a point. -/
@[simp] theorem mirror_descent_update_objective_apply
    (ω : E → ℝ) (x g y : E) (t : ℝ) :
    mirror_descent_update_objective ω x g t y =
      inner ℝ (t • g - ∇ ω x) y + ω y := rfl

/-- Sequences of iterates, selected Euclidean subgradients, and positive stepsizes form a
mirror-descent trajectory when each iterate satisfies the domain and feasibility conditions and
the next iterate minimizes the one-step objective over the feasible set. -/
def is_mirror_descent_trajectory
    (f ω : E → ℝ) (C : Set E) (x g : ℕ → E) (t : ℕ → ℝ) : Prop :=
  ∀ k,
    x k ∈ C ∩ subdifferential_domain ω.toEReal ∧
      g k ∈ euclideanSubdifferentialAt f (x k) ∧
      0 < t k ∧
      IsMinOn (mirror_descent_update_objective ω (x k) (g k) (t k)) C (x (k + 1))

/-- The defining conditions of a mirror-descent trajectory at a given iteration. -/
theorem is_mirror_descent_trajectory_step
    {f ω : E → ℝ} {C : Set E} {x g : ℕ → E} {t : ℕ → ℝ}
    (h : is_mirror_descent_trajectory f ω C x g t) (k : ℕ) :
    x k ∈ C ∩ subdifferential_domain ω.toEReal ∧
      g k ∈ euclideanSubdifferentialAt f (x k) ∧
      0 < t k ∧
      IsMinOn (mirror_descent_update_objective ω (x k) (g k) (t k)) C (x (k + 1)) :=
  h k

/-- Every iterate of a mirror-descent trajectory is feasible. -/
theorem is_mirror_descent_trajectory.mem_feasible_set
    {f ω : E → ℝ} {C : Set E} {x g : ℕ → E} {t : ℕ → ℝ}
    (h : is_mirror_descent_trajectory f ω C x g t) (k : ℕ) :
    x k ∈ C :=
  (is_mirror_descent_trajectory_step h k).1.1

/-- Every iterate of a mirror-descent trajectory lies in the mirror-map subdifferential domain. -/
theorem is_mirror_descent_trajectory.mem_subdifferential_domain
    {f ω : E → ℝ} {C : Set E} {x g : ℕ → E} {t : ℕ → ℝ}
    (h : is_mirror_descent_trajectory f ω C x g t) (k : ℕ) :
    x k ∈ subdifferential_domain ω.toEReal :=
  (is_mirror_descent_trajectory_step h k).1.2

/-- The selected vector at each iterate is a Euclidean subgradient of the objective. -/
theorem is_mirror_descent_trajectory.subgradient_mem
    {f ω : E → ℝ} {C : Set E} {x g : ℕ → E} {t : ℕ → ℝ}
    (h : is_mirror_descent_trajectory f ω C x g t) (k : ℕ) :
    g k ∈ euclideanSubdifferentialAt f (x k) :=
  (is_mirror_descent_trajectory_step h k).2.1

/-- Every selected stepsize in a mirror-descent trajectory is positive. -/
theorem is_mirror_descent_trajectory.stepsize_pos
    {f ω : E → ℝ} {C : Set E} {x g : ℕ → E} {t : ℕ → ℝ}
    (h : is_mirror_descent_trajectory f ω C x g t) (k : ℕ) :
    0 < t k :=
  (is_mirror_descent_trajectory_step h k).2.2.1

/-- The next iterate minimizes the one-step objective over the feasible set. -/
theorem is_mirror_descent_trajectory.isMinOn
    {f ω : E → ℝ} {C : Set E} {x g : ℕ → E} {t : ℕ → ℝ}
    (h : is_mirror_descent_trajectory f ω C x g t) (k : ℕ) :
    IsMinOn (mirror_descent_update_objective ω (x k) (g k) (t k)) C (x (k + 1)) :=
  (is_mirror_descent_trajectory_step h k).2.2.2

end
end ReasLib.Optimization.Algorithms.MirrorDescent

alias mirror_descent_update_objective :=
  ReasLib.Optimization.Algorithms.MirrorDescent.mirror_descent_update_objective
alias mirror_descent_update_objective_apply :=
  ReasLib.Optimization.Algorithms.MirrorDescent.mirror_descent_update_objective_apply
alias is_mirror_descent_trajectory :=
  ReasLib.Optimization.Algorithms.MirrorDescent.is_mirror_descent_trajectory
alias is_mirror_descent_trajectory_step :=
  ReasLib.Optimization.Algorithms.MirrorDescent.is_mirror_descent_trajectory_step
alias is_mirror_descent_trajectory.mem_feasible_set :=
  ReasLib.Optimization.Algorithms.MirrorDescent.is_mirror_descent_trajectory.mem_feasible_set
alias is_mirror_descent_trajectory.mem_subdifferential_domain :=
  ReasLib.Optimization.Algorithms.MirrorDescent.is_mirror_descent_trajectory.mem_subdifferential_domain
alias is_mirror_descent_trajectory.subgradient_mem :=
  ReasLib.Optimization.Algorithms.MirrorDescent.is_mirror_descent_trajectory.subgradient_mem
alias is_mirror_descent_trajectory.stepsize_pos :=
  ReasLib.Optimization.Algorithms.MirrorDescent.is_mirror_descent_trajectory.stepsize_pos
alias is_mirror_descent_trajectory.isMinOn :=
  ReasLib.Optimization.Algorithms.MirrorDescent.is_mirror_descent_trajectory.isMinOn

export ReasLib.Optimization.Algorithms.MirrorDescent (
  mirror_descent_update_objective
  mirror_descent_update_objective_apply
  is_mirror_descent_trajectory
  is_mirror_descent_trajectory_step
  is_mirror_descent_trajectory.mem_feasible_set
  is_mirror_descent_trajectory.mem_subdifferential_domain
  is_mirror_descent_trajectory.subgradient_mem
  is_mirror_descent_trajectory.stepsize_pos
  is_mirror_descent_trajectory.isMinOn)

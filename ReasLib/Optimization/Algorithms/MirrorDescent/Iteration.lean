
/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Order.Filter.Extr
public import ReasLib.Analysis.Convex.StrongDualSubdifferential
public import ReasLib.Analysis.Convex.Subdifferential.ContinuousDual

/-!
# Composite mirror-descent iteration

The Mirror-C step minimizes an extended-real objective formed by adding the
mirror potential and the scaled composite penalty to a continuous linear
functional. The linear term is the scaled chosen subgradient of `f` minus the
derivative of the real part of the mirror potential at the current iterate.

`is_mirror_c_trajectory` records the domain conditions, subgradient membership,
positive step size, and global minimization condition at every iteration.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 9
-/

@[expose] public section

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The continuous linear functional `t s - ω'(xk)` appearing in the one-step Mirror-C problem. -/
def mirror_c_problem_functional
    (ω : E → EReal) (xk : E) (s : StrongDual ℝ E) (t : ℝ) : StrongDual ℝ E :=
  t • s - fderiv ℝ (fun y ↦ (ω y).toReal) xk

-- Proof sketch: unfold `mirror_c_problem_functional`; evaluation at `x` is exactly the displayed
-- linear functional `t s x - ω'(xk)(x)`.
/-- Evaluating the Mirror-C problem functional at `x` gives the scalar linear term
`t s(x) - ω'(xk)(x)`. -/
@[simp] theorem mirror_c_problem_functional_apply
    (ω : E → EReal) (xk x : E) (s : StrongDual ℝ E) (t : ℝ) :
    mirror_c_problem_functional ω xk s t x =
      t * s x - fderiv ℝ (fun y ↦ (ω y).toReal) xk x :=
  rfl

/-- The extended-real-valued composite mirror-descent objective
`x ↦ (t s - ω'(xk))(x) + t g(x) + ω(x)` for a continuous linear functional `s`. -/
def mirror_c_update_objective
    (g ω : E → EReal) (xk : E) (s : StrongDual ℝ E) (t : ℝ) : E → EReal :=
  fun x ↦
    (((mirror_c_problem_functional ω xk s t x : ℝ) : EReal) +
      (t : EReal) * g x) +
      ω x

-- Proof sketch: unfold `mirror_c_update_objective`; the displayed identity is exactly its
-- defining lambda expression.
/-- Evaluating the Mirror-C one-step objective at `x` gives the linear term
`(t s - ω'(xk))(x)` together with the composite penalty `t g(x) + ω(x)`. -/
@[simp] theorem mirror_c_update_objective_apply
    (g ω : E → EReal) (xk x : E) (s : StrongDual ℝ E) (t : ℝ) :
    mirror_c_update_objective g ω xk s t x =
      (((mirror_c_problem_functional ω xk s t x : ℝ) : EReal) +
        (t : EReal) * g x) +
        ω x := rfl

/-- Sequences of iterates `x`, chosen continuous-dual subgradients `s`, and stepsizes `t`
form a composite mirror-descent trajectory for `f + g` with potential `ω` when each current
iterate lies in the effective domain of `g` and the algebraic subdifferential domain of `ω`,
each `s k` belongs to `∂ₛ f(x k)`, each `t k` is positive, and each next iterate globally
minimizes the corresponding composite mirror-descent objective. -/
def is_mirror_c_trajectory
    (f g ω : E → EReal) (x : ℕ → E) (s : ℕ → StrongDual ℝ E) (t : ℕ → ℝ) : Prop :=
  ∀ k,
    x k ∈ effective_domain g ∩ subdifferential_domain ω ∧
      s k ∈ ∂ₛ f(x k) ∧
      0 < t k ∧
      IsMinOn (mirror_c_update_objective g ω (x k) (s k) (t k)) Set.univ (x (k + 1))

-- Proof sketch: specialize the defining universal clause in
-- `is_mirror_c_trajectory f g ω x s t` at the iteration index `k`.
/-- A Mirror-C trajectory satisfies the domain, chosen-subgradient, positive-stepsize, and one-step
minimization conditions at each iteration. -/
theorem is_mirror_c_trajectory_step
    {f g ω : E → EReal} {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}
    (h : is_mirror_c_trajectory f g ω x s t) (k : ℕ) :
    x k ∈ effective_domain g ∩ subdifferential_domain ω ∧
      s k ∈ ∂ₛ f(x k) ∧
      0 < t k ∧
      IsMinOn (mirror_c_update_objective g ω (x k) (s k) (t k)) Set.univ (x (k + 1)) :=
  h k

/-- A Mirror-C trajectory keeps every iterate in the effective domain of `g`. -/
theorem is_mirror_c_trajectory.mem_effective_domain
    {f g ω : E → EReal} {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}
    (h : is_mirror_c_trajectory f g ω x s t) (k : ℕ) :
    x k ∈ effective_domain g :=
  (is_mirror_c_trajectory_step h k).1.1

/-- A Mirror-C trajectory keeps every iterate in the subdifferential domain `dom(∂ ω)`. -/
theorem is_mirror_c_trajectory.mem_subdifferential_domain
    {f g ω : E → EReal} {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}
    (h : is_mirror_c_trajectory f g ω x s t) (k : ℕ) :
    x k ∈ subdifferential_domain ω :=
  (is_mirror_c_trajectory_step h k).1.2

/-- A Mirror-C trajectory chooses a strong-dual subgradient of `f` at each iterate. -/
theorem is_mirror_c_trajectory.subgradient_mem
    {f g ω : E → EReal} {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}
    (h : is_mirror_c_trajectory f g ω x s t) (k : ℕ) :
    s k ∈ ∂ₛ f(x k) :=
  (is_mirror_c_trajectory_step h k).2.1

/-- A Mirror-C trajectory uses positive stepsizes. -/
theorem is_mirror_c_trajectory.stepsize_pos
    {f g ω : E → EReal} {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}
    (h : is_mirror_c_trajectory f g ω x s t) (k : ℕ) :
    0 < t k :=
  (is_mirror_c_trajectory_step h k).2.2.1

/-- A Mirror-C trajectory makes the next iterate a global minimizer of the one-step objective. -/
theorem is_mirror_c_trajectory.isMinOn
    {f g ω : E → EReal} {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}
    (h : is_mirror_c_trajectory f g ω x s t) (k : ℕ) :
    IsMinOn (mirror_c_update_objective g ω (x k) (s k) (t k)) Set.univ (x (k + 1)) :=
  (is_mirror_c_trajectory_step h k).2.2.2

end

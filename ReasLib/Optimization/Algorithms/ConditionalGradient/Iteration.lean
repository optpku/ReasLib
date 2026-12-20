/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Optimization.Algorithms.ConditionalGradient.Subproblem
public import ReasLib.Optimization.Algorithms.ConditionalGradient.FundamentalInequality

/-!
# Generalized conditional-gradient trajectories

Each step minimizes the linearization of the smooth term plus the extended-real
regularizer, then moves along the segment from the current iterate to the selected
minimizer. The trajectory starts in the effective domain of the regularizer. If the
regularizer is convex and never takes the value `⊥`, every iterate stays in that domain.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 13.
-/

@[expose] public section

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A generalized conditional-gradient trajectory consists of an initial point in the effective
domain, a minimizer of the linearized subproblem at every iterate, and the affine update toward
that minimizer with a parameter in `[0, 1]`. -/
structure is_generalized_conditional_gradient_trajectory
    (f : E → ℝ) (g : E → EReal) (x p : ℕ → E) (t : ℕ → Set.Icc (0 : ℝ) 1) : Prop where
  /-- The initial iterate lies in the effective domain of `g`. -/
  zero_mem_effective_domain : x 0 ∈ effective_domain g
  /-- At each iteration, the chosen search point minimizes the linearized subproblem. -/
  argmin_mem (k : ℕ) : p k ∈ generalized_conditional_gradient_argmin f g (x k)
  /-- The next iterate is obtained by the convex-combination update. -/
  step_eq (k : ℕ) : x (k + 1) = x k + (t k : ℝ) • (p k - x k)

/-- Construct a generalized conditional-gradient trajectory from its initial-domain, argmin, and
affine-step clauses. -/
def is_generalized_conditional_gradient_trajectory.of_clauses
    {f : E → ℝ} {g : E → EReal} {x p : ℕ → E}
    {t : ℕ → Set.Icc (0 : ℝ) 1}
    (h₀ : x 0 ∈ effective_domain g)
    (harg : ∀ k, p k ∈ generalized_conditional_gradient_argmin f g (x k))
    (hstep : ∀ k, x (k + 1) = x k + (t k : ℝ) • (p k - x k)) :
    is_generalized_conditional_gradient_trajectory f g x p t :=
  { zero_mem_effective_domain := h₀
    argmin_mem := harg
    step_eq := hstep }

/-- A generalized conditional-gradient trajectory starts from a point of the effective domain. -/
theorem is_generalized_conditional_gradient_trajectory_zero
    {f : E → ℝ} {g : E → EReal} {x p : ℕ → E}
    {t : ℕ → Set.Icc (0 : ℝ) 1}
    (h : is_generalized_conditional_gradient_trajectory f g x p t) :
    x 0 ∈ effective_domain g :=
  h.zero_mem_effective_domain

/-- At each iteration, a generalized conditional-gradient trajectory chooses a minimizer of the
linearized subproblem at the current iterate. -/
theorem is_generalized_conditional_gradient_trajectory_argmin
    {f : E → ℝ} {g : E → EReal} {x p : ℕ → E}
    {t : ℕ → Set.Icc (0 : ℝ) 1}
    (h : is_generalized_conditional_gradient_trajectory f g x p t) (k : ℕ) :
    p k ∈ generalized_conditional_gradient_argmin f g (x k) :=
  h.argmin_mem k

/-- At each iteration, a generalized conditional-gradient trajectory chooses a minimizer and
updates by the prescribed affine step. -/
theorem is_generalized_conditional_gradient_trajectory_step
    {f : E → ℝ} {g : E → EReal} {x p : ℕ → E}
    {t : ℕ → Set.Icc (0 : ℝ) 1}
    (h : is_generalized_conditional_gradient_trajectory f g x p t) (k : ℕ) :
    p k ∈ generalized_conditional_gradient_argmin f g (x k) ∧
      x (k + 1) = x k + (t k : ℝ) • (p k - x k) :=
  ⟨h.argmin_mem k, h.step_eq k⟩

/-- Every iterate of a generalized conditional-gradient trajectory remains in the effective
domain when the regularizer is convex and nowhere bottom. -/
theorem is_generalized_conditional_gradient_trajectory_mem_effective_domain
    {f : E → ℝ} {g : E → EReal}
    (hg_ne_bot : ∀ y, g y ≠ ⊥)
    (hg_convex : is_convex_function g)
    {x p : ℕ → E} {t : ℕ → Set.Icc (0 : ℝ) 1}
    (htraj : is_generalized_conditional_gradient_trajectory f g x p t) :
    ∀ k : ℕ, x k ∈ effective_domain g := by
  intro k
  induction k with
  | zero => exact htraj.zero_mem_effective_domain
  | succ k hk =>
    rcases is_generalized_conditional_gradient_trajectory_step htraj k with ⟨hp, hstep⟩
    have hpdom := generalized_conditional_gradient_argmin_mem_effective_domain hk hp
    have hcombo := combo_mem_effective_domain_of_is_convex_function hg_convex hpdom hk (t k).2
    have hrewrite :
        x (k + 1) = (t k : ℝ) • p k + (1 - (t k : ℝ)) • x k := by
      have hxscale :
          x k - (t k : ℝ) • x k = (1 - (t k : ℝ)) • x k := by
        simpa using (sub_smul (1 : ℝ) (t k : ℝ) (x k)).symm
      calc
        x (k + 1) = x k + (t k : ℝ) • (p k - x k) := hstep
        _ = x k + ((t k : ℝ) • p k - (t k : ℝ) • x k) := by rw [smul_sub]
        _ = (t k : ℝ) • p k + (x k - (t k : ℝ) • x k) := by abel
        _ = (t k : ℝ) • p k + (1 - (t k : ℝ)) • x k := by rw [hxscale]
    rw [hrewrite]
    exact hcombo

end

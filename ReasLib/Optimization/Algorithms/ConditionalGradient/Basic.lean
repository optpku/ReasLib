/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Function
public import ReasLib.Optimization.Algorithms.ConditionalGradient.Subproblem
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.Closure
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.Filter.Extr
public import ReasLib.Order.Minimizer

/-!
# Conditional-gradient problems and gaps

A conditional-gradient problem minimizes a convex extended-real objective over a
nonempty compact convex set contained in its open effective domain, where the real
restriction of the objective is differentiable. For a composite objective, the
generalized gap compares the linearization of the smooth term plus the nonsmooth term
at the current point and at a trial point. The supremum of these gaps is attained at
any minimizer of the linearized composite subproblem.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 13.
-/

@[expose] public section

universe u

section

variable {E : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A conditional-gradient problem has a nonempty convex compact feasible set and a convex
extended-real-valued objective that never takes the value `⊥`, with an open effective domain
containing the feasible set and a differentiable real-valued restriction on that domain. -/
class IsConditionalGradientProblem (f : E → EReal) (C : Set E) : Prop where
  f_ne_bot (x : E) : f x ≠ ⊥
  constraint_nonempty : C.Nonempty
  constraint_convex : Convex ℝ C
  constraint_compact : IsCompact C
  f_convex : is_convex_function f
  feasible_subset_effective_domain : C ⊆ effective_domain f
  f_effective_domain_open : IsOpen (effective_domain f)
  f_toReal_differentiableOn_effective_domain :
    DifferentiableOn ℝ (fun x ↦ (f x).toReal) (effective_domain f)

/-- Avoidance of `⊥`, nonemptiness, convexity and compactness of the feasible set, convexity
of the objective, feasibility within its open effective domain, and differentiability of its
real-valued restriction on that domain form a conditional-gradient problem. -/
instance IsConditionalGradientProblem.of_facts (f : E → EReal) (C : Set E)
    [facts : Fact ((∀ x : E, f x ≠ ⊥) ∧ C.Nonempty ∧ Convex ℝ C ∧ IsCompact C ∧
      is_convex_function f ∧ C ⊆ effective_domain f ∧ IsOpen (effective_domain f) ∧
      DifferentiableOn ℝ (fun x ↦ (f x).toReal) (effective_domain f))] :
    IsConditionalGradientProblem f C where
  f_ne_bot := facts.out.1
  constraint_nonempty := facts.out.2.1
  constraint_convex := facts.out.2.2.1
  constraint_compact := facts.out.2.2.2.1
  f_convex := facts.out.2.2.2.2.1
  feasible_subset_effective_domain := facts.out.2.2.2.2.2.1
  f_effective_domain_open := facts.out.2.2.2.2.2.2.1
  f_toReal_differentiableOn_effective_domain := facts.out.2.2.2.2.2.2.2

/-- The objective of a conditional-gradient problem is a proper extended-real-valued function. -/
-- The feasible set is not inferred from the objective; apply this theorem explicitly.
theorem IsConditionalGradientProblem.isProperExtendedRealFunction
    {f : E → EReal} {C : Set E} (h : IsConditionalGradientProblem f C) :
    IsProperExtendedRealFunction f where
  ne_bot := h.f_ne_bot
  effective_domain_nonempty := by
    rcases h.constraint_nonempty with ⟨x, hx⟩
    exact ⟨x, h.feasible_subset_effective_domain hx⟩

/-- A conditional-gradient problem places every feasible point in the interior of the effective
domain of the objective. -/
theorem IsConditionalGradientProblem.feasible_subset_interior_effective_domain
    {f : E → EReal} {C : Set E} (h : IsConditionalGradientProblem f C) :
    C ⊆ interior (effective_domain f) := by
  simpa [h.f_effective_domain_open.interior_eq] using h.feasible_subset_effective_domain

end

noncomputable section

open scoped Gradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The generalized conditional-gradient gap at `x` is the difference between the linearized
objective values at `x` and at a search point. -/
def generalized_conditional_gradient_gap_objective
    (f : E → ℝ) (g : E → EReal) (x : E) : E → EReal :=
  fun p ↦
    (((inner ℝ x (∇ f x) : ℝ) : EReal) + g x) -
      (((inner ℝ p (∇ f x) : ℝ) : EReal) + g p)

/-- Evaluating the generalized conditional-gradient gap gives
`⟪∇ f(x), x - p⟫ + g(x) - g(p)`. -/
theorem generalized_conditional_gradient_gap_objective_apply
    (f : E → ℝ) (g : E → EReal) (x p : E) :
    generalized_conditional_gradient_gap_objective f g x p =
      ((inner ℝ (∇ f x) (x - p) : ℝ) : EReal) + g x - g p := by
  -- Expand the gap as the value of the linearized subproblem at `x` minus its value at `p`.
  rw [generalized_conditional_gradient_gap_objective]
  -- Normalize the negated subproblem value and then combine the finite inner-product terms.
  have hneg :
      -((((inner ℝ p (∇ f x) : ℝ) : EReal) + g p)) =
        -((inner ℝ p (∇ f x) : ℝ) : EReal) - g p := by
    exact EReal.neg_add (by simp) (by simp)
  have hcoe :
      (((inner ℝ x (∇ f x) : ℝ) : EReal) + -((inner ℝ p (∇ f x) : ℝ) : EReal)) =
        (((inner ℝ x (∇ f x) - inner ℝ p (∇ f x) : ℝ) : EReal)) := by
    rw [← sub_eq_add_neg, ← EReal.coe_sub]
  have hinner :
      inner ℝ x (∇ f x) - inner ℝ p (∇ f x) =
        inner ℝ (∇ f x) (x - p) := by
    rw [real_inner_comm (∇ f x) x, real_inner_comm (∇ f x) p, ← inner_sub_right]
  calc
    (((inner ℝ x (∇ f x) : ℝ) : EReal) + g x) -
        (((inner ℝ p (∇ f x) : ℝ) : EReal) + g p) =
      (((inner ℝ x (∇ f x) : ℝ) : EReal) + g x) +
        (-((inner ℝ p (∇ f x) : ℝ) : EReal) - g p) := by
          rw [sub_eq_add_neg, hneg]
    _ =
      ((((inner ℝ x (∇ f x) : ℝ) : EReal) + -((inner ℝ p (∇ f x) : ℝ) : EReal)) + g x) -
        g p := by
          simp only [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    _ = (((inner ℝ x (∇ f x) - inner ℝ p (∇ f x) : ℝ) : EReal) + g x) - g p := by
          rw [hcoe]
    _ = ((inner ℝ (∇ f x) (x - p) : ℝ) : EReal) + g x - g p := by
          rw [hinner]

/-- The generalized conditional-gradient norm is the supremum of the gap values over all
search points. -/
def generalized_conditional_gradient_norm
    (f : E → ℝ) (g : E → EReal) (x : E) : EReal :=
  sSup (Set.range (generalized_conditional_gradient_gap_objective f g x))

/-- The generalized conditional-gradient norm equals the supremum of the gap range. -/
theorem generalized_conditional_gradient_norm_eq_sSup_gap_objective
    (f : E → ℝ) (g : E → EReal) (x : E) :
    generalized_conditional_gradient_norm f g x = sSup (Set.range (generalized_conditional_gradient_gap_objective f g x)) :=
  rfl

/-- The generalized conditional-gradient norm equals the supremum of
`⟪∇ f(x), x - p⟫ + g(x) - g(p)` over all search points. -/
theorem generalized_conditional_gradient_norm_eq_sSup_inner_sub_add_sub
    (f : E → ℝ) (g : E → EReal) (x : E) :
    generalized_conditional_gradient_norm f g x =
      sSup (Set.range (fun p ↦ ((inner ℝ (∇ f x) (x - p) : ℝ) : EReal) + g x - g p)) := by
  rw [generalized_conditional_gradient_norm_eq_sSup_gap_objective]
  apply congrArg sSup
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨p, ?_⟩
    exact (generalized_conditional_gradient_gap_objective_apply f g x p).symm
  · rintro ⟨p, hp⟩
    refine ⟨p, ?_⟩
    exact (generalized_conditional_gradient_gap_objective_apply f g x p).trans hp

/-- Any global minimizer of the linearized objective realizes the greatest value of the
generalized conditional-gradient gap. -/
theorem generalized_conditional_gradient_gap_objective_isGreatest_of_mem_argmin
    {f : E → ℝ} {g : E → EReal} {x p : E}
    (hp : p ∈ unconstrained_problem_solutions
      (fun q ↦ ((inner ℝ q (∇ f x) : ℝ) : EReal) + g q)) :
    IsGreatest (Set.range (generalized_conditional_gradient_gap_objective f g x))
      (generalized_conditional_gradient_gap_objective f g x p) := by
  -- Rewrite argmin membership as pointwise minimality of the linearized subproblem.
  rw [mem_unconstrained_problem_solutions_iff, isMinOn_univ_iff] at hp
  refine ⟨Set.mem_range_self p, ?_⟩
  -- The gap is a fixed base value minus the subproblem value, so a minimizer maximizes the gap.
  rintro _ ⟨y, rfl⟩
  unfold generalized_conditional_gradient_gap_objective
  exact EReal.sub_le_sub le_rfl (hp y)

/-- Any global minimizer of the linearized objective attains the supremum defining the
generalized conditional-gradient norm. -/
theorem generalized_conditional_gradient_norm_eq_of_mem_argmin
    {f : E → ℝ} {g : E → EReal} {x p : E}
    (hp : p ∈ unconstrained_problem_solutions
      (fun q ↦ ((inner ℝ q (∇ f x) : ℝ) : EReal) + g q)) :
    generalized_conditional_gradient_norm f g x = generalized_conditional_gradient_gap_objective f g x p := by
  -- Replace the norm by the supremum of the gap range and identify that supremum with its
  -- greatest element coming from the chosen minimizer.
  rw [generalized_conditional_gradient_norm_eq_sSup_gap_objective]
  exact (generalized_conditional_gradient_gap_objective_isGreatest_of_mem_argmin hp).csSup_eq

/-- A generalized conditional-gradient selection assigns each effective-domain point a minimizer
of the corresponding linearized subproblem. -/
def IsGeneralizedConditionalGradientSelection
    (f g : E → EReal) (p : effective_domain f → E) : Prop :=
  ∀ x : effective_domain f,
    p x ∈ generalized_conditional_gradient_argmin (fun y ↦ (f y).toReal) g x

/-- A generalized conditional-gradient selection evaluates the canonical norm by its selected
search point's gap objective. -/
theorem generalized_conditional_gradient_norm_eq_of_selection
    {f g : E → EReal} {p : effective_domain f → E}
    (hselection : IsGeneralizedConditionalGradientSelection f g p) (x : effective_domain f) :
    generalized_conditional_gradient_norm (fun y ↦ (f y).toReal) g x =
      generalized_conditional_gradient_gap_objective
        (fun y ↦ (f y).toReal) g x (p x) :=
  generalized_conditional_gradient_norm_eq_of_mem_argmin (hselection x)

end

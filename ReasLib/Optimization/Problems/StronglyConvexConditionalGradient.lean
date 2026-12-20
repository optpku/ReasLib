/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ConditionalGradient.Basic
public import ReasLib.Optimization.Problems.GeneralizedConditionalGradient
public import ReasLib.Analysis.Convex.StrongSet
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.ConstrainedFunction
public import ReasLib.Analysis.Convex.Distance
public import ReasLib.Order.Minimizer
public import ReasLib.Topology.Semicontinuity.EReal
public import ReasLib.Analysis.Calculus.LSmooth

/-!
# Conditional gradient on strongly convex sets

The standing assumptions combine a nonempty compact strongly convex feasible
set with a convex objective that is smooth on its open effective domain. The
gradient norm is uniformly bounded below by a positive constant on the feasible
set.

The assumptions give an ordinary conditional-gradient problem for the finite
objective and a generalized conditional-gradient problem using the feasible
set's indicator. The constrained objective attains its minimum by lower
semicontinuity and compactness.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 13.
-/

@[expose] public section

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A strongly convex conditional-gradient problem consists of an extended-real objective and a
that `f` never takes the value `⊥`, the constrained feasible set `C` is nonempty and compact,
`f` is convex with `C ⊆ dom(f)` and open effective domain, `σ > 0`, `C` is `σ`-strongly convex
in the primitive sense `Set.StrongConvex C σ`, `x ↦ (f x).toReal` is `L_f`-smooth on `dom(f)`
with `L_f > 0`, and the gradient norm on `C` is bounded below by `δ > 0`, for the constrained
problem `min {f x : x ∈ C}`. The baseline owner `IsConditionalGradientProblem f C` is derived from these assumptions. The
canonical optimizer set `constrained_problem_solutions f C` is derived rather than stored as a
primitive field. -/
class IsStronglyConvexConditionalGradientProblem
    (f : E → EReal) (C : Set E) (σ δ : ℝ) (Lf : NNReal) : Prop where
  f_ne_bot (x : E) : f x ≠ ⊥
  constraint_nonempty : C.Nonempty
  constraint_compact : IsCompact C
  f_convex : is_convex_function f
  feasible_subset_effective_domain : C ⊆ effective_domain f
  f_effective_domain_open : IsOpen (effective_domain f)
  sigma_pos : 0 < σ
  strongConvex : Set.StrongConvex C σ
  f_toReal_smooth_on_effective_domain :
    is_l_smooth_on (fun x ↦ (f x).toReal) (effective_domain f) Lf
  Lf_pos : 0 < (Lf : ℝ)
  delta_pos : 0 < δ
  gradient_norm_lower_bound {x : E} (hx : x ∈ C) :
    δ ≤ ‖∇ (fun y ↦ (f y).toReal) x‖

namespace IsStronglyConvexConditionalGradientProblem

theorem constraint_convex
    {f : E → EReal} {C : Set E} {σ δ : ℝ} {Lf : NNReal}
    (h : IsStronglyConvexConditionalGradientProblem f C σ δ Lf) :
    Convex ℝ C :=
  h.strongConvex.convex h.sigma_pos.le

theorem f_toReal_differentiableOn_effective_domain
    {f : E → EReal} {C : Set E} {σ δ : ℝ} {Lf : NNReal}
    (h : IsStronglyConvexConditionalGradientProblem f C σ δ Lf) :
    DifferentiableOn ℝ (fun x ↦ (f x).toReal) (effective_domain f) :=
  fun x hx ↦ (h.f_toReal_smooth_on_effective_domain.1 x hx).differentiableWithinAt

theorem toIsConditionalGradientProblem
    {f : E → EReal} {C : Set E} {σ δ : ℝ} {Lf : NNReal}
    (h : IsStronglyConvexConditionalGradientProblem f C σ δ Lf) :
    IsConditionalGradientProblem f C where
  f_ne_bot := h.f_ne_bot
  constraint_nonempty := h.constraint_nonempty
  constraint_convex := h.constraint_convex
  constraint_compact := h.constraint_compact
  f_convex := h.f_convex
  feasible_subset_effective_domain := h.feasible_subset_effective_domain
  f_effective_domain_open := h.f_effective_domain_open
  f_toReal_differentiableOn_effective_domain :=
    h.f_toReal_differentiableOn_effective_domain

theorem toIsGeneralizedConditionalGradientProblem
    {f : E → EReal} {C : Set E} {σ δ : ℝ} {Lf : NNReal}
    (h : IsStronglyConvexConditionalGradientProblem f C σ δ Lf) :
    IsGeneralizedConditionalGradientProblem f (extendedIndicator C) Lf := by
  have h_indicator_proper : IsProperExtendedRealFunction (extendedIndicator C) := by
    refine
      { ne_bot := ?_
        effective_domain_nonempty := ?_ }
    · intro x
      by_cases hx : x ∈ C <;> simp [extendedIndicator, hx]
    · rcases h.constraint_nonempty with ⟨x, hx⟩
      exact ⟨x, by simpa using hx⟩
  have h_zero_convex : is_convex_function (0 : E → EReal) := by
    refine (is_convex_function_iff_convexOn_toReal ?_).2 ?_
    · intro x hx
      simp
    · simpa [effective_domain] using
        (convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set E)))
  have h_indicator_convex : is_convex_function (extendedIndicator C) :=
    extendedIndicator_isConvexFunction_of_convex C h.constraint_convex
  refine
    { toIsProperExtendedRealFunction := h_indicator_proper
      g_closed :=
        (extendedIndicator_lowerSemicontinuous_iff_isClosed C).2 h.constraint_compact.isClosed
      g_convex := h_indicator_convex
      g_effective_domain_compact := by
        simpa [effective_domain_extendedIndicator] using h.constraint_compact
      f_ne_bot := h.f_ne_bot
      f_effective_domain_open := h.f_effective_domain_open
      f_effective_domain_convex :=
        effective_domain_convex_of_is_convex_function h.f_convex
      g_effective_domain_subset_f_effective_domain := by
        simpa [effective_domain_extendedIndicator] using h.feasible_subset_effective_domain
      f_toReal_smooth_on_effective_domain := h.f_toReal_smooth_on_effective_domain
      Lf_pos := h.Lf_pos }

/-- These assumptions canonically induce the positive, nonempty strongly-convex-set predicate. -/
theorem stronglyConvexWith
    {f : E → EReal} {C : Set E} {σ δ : ℝ} {Lf : NNReal}
    (h : IsStronglyConvexConditionalGradientProblem f C σ δ Lf) :
    Set.StronglyConvexWith C σ where
  sigma_pos := h.sigma_pos
  nonempty := h.constraint_nonempty
  strongConvex := h.strongConvex

/-- The strongly convex conditional-gradient standing assumptions are proof-irrelevant. -/
instance instSubsingleton
    {f : E → EReal} {C : Set E} {σ δ : ℝ} {Lf : NNReal}
    : Subsingleton (IsStronglyConvexConditionalGradientProblem f C σ δ Lf) :=
  inferInstance

/-- The feasible set meets the effective domain of the objective. -/
theorem constraint_inter_effective_domain_nonempty
    {f : E → EReal} {C : Set E} {σ δ : ℝ} {Lf : NNReal}
    (h : IsStronglyConvexConditionalGradientProblem f C σ δ Lf) :
    (C ∩ effective_domain f).Nonempty := by
  rcases h.constraint_nonempty with ⟨x, hx⟩
  exact ⟨x, hx, h.feasible_subset_effective_domain hx⟩

/-- On the feasible set, lower semicontinuity follows from continuity of the smooth finite-valued
restriction `x ↦ (f x).toReal` on the effective domain. -/
theorem lowerSemicontinuousOn_constraint
    {f : E → EReal} {C : Set E} {σ δ : ℝ} {Lf : NNReal}
    (h : IsStronglyConvexConditionalGradientProblem f C σ δ Lf) :
    LowerSemicontinuousOn f C := by
  have hf_cont : ContinuousOn (fun x ↦ ((f x).toReal : EReal)) C := by
    refine
      (continuous_coe_real_ereal.continuousOn : ContinuousOn ((↑) : ℝ → EReal) Set.univ).comp
        ?_ ?_
    · intro x hx
      exact
        ((h.f_toReal_smooth_on_effective_domain.1 x
          (h.feasible_subset_effective_domain hx)).continuousAt).continuousWithinAt
    · intro x hx
      simp
  intro x hx
  refine (hf_cont.lowerSemicontinuousOn x hx).congr_of_eventuallyEq hx ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp [EReal.coe_toReal
    (mem_effective_domain.mp (h.feasible_subset_effective_domain hy)).ne
    (h.f_ne_bot y)]

/-- Compactness and lower semicontinuity imply attainment of the constrained minimum on the
canonical solution set `constrained_problem_solutions f C`. -/
theorem constrained_problem_solutions_nonempty
    {f : E → EReal} {C : Set E} {σ δ : ℝ} {Lf : NNReal}
    (h : IsStronglyConvexConditionalGradientProblem f C σ δ Lf) :
    (constrained_problem_solutions f C).Nonempty := by
  obtain ⟨x, hx, hxmin⟩ :=
    exists_isMinOn_on_compact f C h.lowerSemicontinuousOn_constraint h.constraint_compact
      h.constraint_inter_effective_domain_nonempty
  refine ⟨x, ?_⟩
  simpa using (show x ∈ C ∧ IsMinOn f C x from ⟨hx.1, hxmin⟩)


end IsStronglyConvexConditionalGradientProblem

end

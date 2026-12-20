/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Function
public import ReasLib.Analysis.Calculus.LSmooth
public import ReasLib.Analysis.Calculus.ERealDifferentiability
public import Mathlib.Topology.Semicontinuity.Basic
public import ReasLib.Topology.Semicontinuity.EReal
public import ReasLib.Optimization.Optimality.CompositeObjective

/-!
# Composite problems for generalized conditional gradient

The objective is `f + g`, where the proper lower semicontinuous convex term `g`
has compact effective domain contained in the open convex effective domain of
the smooth term `f`. The module derives properness and differentiability for
`f`, restricts its smoothness bound to the effective domain of `g`, and uses
lower semicontinuity on that compact domain to obtain a global minimizer.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 13.
-/

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The generalized conditional-gradient hypotheses require `g` to be proper, lower
semicontinuous and convex with compact effective domain, while `f` never takes the value
`-∞`, has open convex effective domain containing `effective_domain g`, and its real-valued
restriction is `Lf`-smooth on that domain with `Lf > 0`. -/
class IsGeneralizedConditionalGradientProblem
    (f g : E → EReal) (Lf : NNReal) : Prop extends IsProperExtendedRealFunction g where
  g_closed : LowerSemicontinuous g
  g_convex : is_convex_function g
  g_effective_domain_compact : IsCompact (effective_domain g)
  f_ne_bot : ∀ x, f x ≠ ⊥
  f_effective_domain_open : IsOpen (effective_domain f)
  f_effective_domain_convex : Convex ℝ (effective_domain f)
  g_effective_domain_subset_f_effective_domain :
    effective_domain g ⊆ effective_domain f
  f_toReal_smooth_on_effective_domain :
    is_l_smooth_on (fun x ↦ (f x).toReal) (effective_domain f) Lf
  Lf_pos : 0 < (Lf : ℝ)

/-- Properness, lower semicontinuity, convexity and compact effective domain of `g`,
avoidance of bottom by `f`, an open convex effective domain of `f` containing that of `g`,
and `Lf`-smoothness of the real restriction of `f` for positive `Lf` give a generalized
conditional-gradient problem. -/
instance IsGeneralizedConditionalGradientProblem.of_facts
    (f g : E → EReal) (Lf : NNReal)
    [facts : Fact (IsProperExtendedRealFunction g ∧ LowerSemicontinuous g ∧
      is_convex_function g ∧ IsCompact (effective_domain g) ∧ (∀ x, f x ≠ ⊥) ∧
      IsOpen (effective_domain f) ∧ Convex ℝ (effective_domain f) ∧
      effective_domain g ⊆ effective_domain f ∧
      is_l_smooth_on (fun x ↦ (f x).toReal) (effective_domain f) Lf ∧ 0 < (Lf : ℝ))] :
    IsGeneralizedConditionalGradientProblem f g Lf where
  toIsProperExtendedRealFunction := facts.out.1
  g_closed := facts.out.2.1
  g_convex := facts.out.2.2.1
  g_effective_domain_compact := facts.out.2.2.2.1
  f_ne_bot := facts.out.2.2.2.2.1
  f_effective_domain_open := facts.out.2.2.2.2.2.1
  f_effective_domain_convex := facts.out.2.2.2.2.2.2.1
  g_effective_domain_subset_f_effective_domain := facts.out.2.2.2.2.2.2.2.1
  f_toReal_smooth_on_effective_domain := facts.out.2.2.2.2.2.2.2.2.1
  Lf_pos := facts.out.2.2.2.2.2.2.2.2.2

/-- The domain compatibility hypothesis and properness of `g` force `effective_domain f` to be
nonempty. -/
theorem IsGeneralizedConditionalGradientProblem.f_effective_domain_nonempty
    {f g : E → EReal} {Lf : NNReal}
    (h : IsGeneralizedConditionalGradientProblem f g Lf) :
    (effective_domain f).Nonempty := by
  rcases h.toIsProperExtendedRealFunction.effective_domain_nonempty with ⟨x, hx⟩
  exact ⟨x, h.g_effective_domain_subset_f_effective_domain hx⟩

/-- A generalized conditional-gradient problem canonically makes the smooth term `f` a proper
extended-real-valued function. -/
theorem IsGeneralizedConditionalGradientProblem.f_proper
    {f g : E → EReal} {Lf : NNReal}
    (h : IsGeneralizedConditionalGradientProblem f g Lf) :
    IsProperExtendedRealFunction f where
  ne_bot := h.f_ne_bot
  effective_domain_nonempty := h.f_effective_domain_nonempty

/-- A generalized conditional-gradient problem supplies properness of its smooth term through an
explicit theorem carrying the complete problem hypothesis. -/
theorem IsGeneralizedConditionalGradientProblem.proper
    {f g : E → EReal} {Lf : NNReal}
    (h : IsGeneralizedConditionalGradientProblem f g Lf) :
    IsProperExtendedRealFunction f :=
  h.f_proper

/-- At every point of its effective domain, the smooth term of a generalized
conditional-gradient problem is differentiable as an extended-real-valued function. -/
theorem IsGeneralizedConditionalGradientProblem.is_differentiable_at
    {f g : E → EReal} {Lf : NNReal}
    (h : IsGeneralizedConditionalGradientProblem f g Lf) (x : effective_domain f) :
    is_differentiable_at f x := by
  have hx_int : (x : E) ∈ interior (effective_domain f) := by
    simp [h.f_effective_domain_open.interior_eq, x.property]
  have hx_finite : (x : E) ∈ interior (finite_domain f) := by
    simpa [finite_domain_eq_effective_domain h.f_ne_bot] using hx_int
  exact ⟨hx_finite, h.f_toReal_smooth_on_effective_domain.1 x x.property⟩

/-- The smooth real restriction supplied by a generalized conditional-gradient problem remains
smooth with the same constant on the effective domain of `g`. -/
theorem IsGeneralizedConditionalGradientProblem.is_l_smooth_on_effective_domain_g
    {f g : E → EReal} {Lf : NNReal}
    (h : IsGeneralizedConditionalGradientProblem f g Lf) :
    is_l_smooth_on (fun x ↦ (f x).toReal) (effective_domain g) Lf := by
  have hsmooth := h.f_toReal_smooth_on_effective_domain
  rw [is_l_smooth_on_iff] at hsmooth ⊢
  constructor
  · intro y hy
    exact hsmooth.1 y (h.g_effective_domain_subset_f_effective_domain hy)
  · intro y hy z hz
    exact hsmooth.2 y (h.g_effective_domain_subset_f_effective_domain hy) z
      (h.g_effective_domain_subset_f_effective_domain hz)

/-- The composite objective is lower semicontinuous on the effective domain of `g`. -/
theorem IsGeneralizedConditionalGradientProblem.composite_model_objective_lowerSemicontinuousOn_effective_domain
    {f g : E → EReal} {Lf : NNReal}
    (h : IsGeneralizedConditionalGradientProblem f g Lf) :
    LowerSemicontinuousOn (f + g) (effective_domain g) := by
  have hf_cont : ContinuousOn (fun x ↦ ((f x).toReal : EReal)) (effective_domain g) := by
    refine
      (continuous_coe_real_ereal.continuousOn : ContinuousOn ((↑) : ℝ → EReal) Set.univ).comp
        ?_ ?_
    · intro x hx
      exact
        ((h.f_toReal_smooth_on_effective_domain.1 x
          (h.g_effective_domain_subset_f_effective_domain hx)).continuousAt).continuousWithinAt
    · intro x hx
      simp
  have hsum :
      LowerSemicontinuousOn (fun x ↦ ((f x).toReal : EReal) + g x) (effective_domain g) := by
    refine hf_cont.lowerSemicontinuousOn.add' (h.g_closed.lowerSemicontinuousOn _) ?_
    intro x hx
    exact EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))
  intro x hx
  refine (hsum x hx).congr_of_eventuallyEq hx ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp [EReal.coe_toReal
    (mem_effective_domain.mp (h.g_effective_domain_subset_f_effective_domain hy)).ne
    (h.f_ne_bot y)]

/-- Compactness and lower semicontinuity yield a global minimizer for the composite objective. -/
theorem generalized_conditional_gradient_optimal_set_nonempty
    {f g : E → EReal} {Lf : NNReal}
    (h : IsGeneralizedConditionalGradientProblem f g Lf) :
    (unconstrained_problem_solutions (f + g)).Nonempty := by
  obtain ⟨y, hy⟩ := h.toIsProperExtendedRealFunction.effective_domain_nonempty
  have hyF : y ∈ effective_domain (f + g) := by
    exact mem_effective_domain.mpr <|
      by
        simpa using
          (EReal.add_lt_top
            (mem_effective_domain.mp (h.g_effective_domain_subset_f_effective_domain hy)).ne
            (mem_effective_domain.mp hy).ne)
  obtain ⟨x, _, hxmin⟩ :=
    exists_isMinOn_on_compact
      (f + g)
      (effective_domain g)
      h.composite_model_objective_lowerSemicontinuousOn_effective_domain
      h.g_effective_domain_compact
      ⟨y, ⟨hy, hyF⟩⟩
  have hxmin_univ : IsMinOn (f + g) Set.univ x :=
    (isMinOn_composite_model_objective_univ_iff_isMinOn_effective_domain
      h.f_ne_bot).2 hxmin
  exact ⟨x, mem_unconstrained_problem_solutions_iff.mpr hxmin_univ⟩

end

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.CompositeProblem
public import ReasLib.Optimization.Algorithms.ProximalGradient.Iteration
public import ReasLib.Optimization.Algorithms.ProximalGradient.StepsizeRule
public import ReasLib.Analysis.Calculus.LinearizationDefect
import ReasLib.Analysis.Convex.FirstOrder
import ReasLib.Optimization.Optimality.CompositeObjective
import ReasLib.Optimization.Algorithms.ProximalGradient.ERealDescent

/-!
# Smooth convex composite minimization

This module packages minimization of a sum of two convex extended-real functions,
where the smooth summand has a Lipschitz gradient on the interior of its domain.
It also treats the fast proximal-gradient setting with a globally smooth,
real-valued summand. The results relate these problem classes, identify objective
values on the optimal set, and give quadratic upper-model and gradient-mapping
estimates for constant and backtracking curvature schedules.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a convex composite smooth minimization problem, both summands are proper, lower
semicontinuous and convex. The effective domain of `g` lies in the interior of that of `f`,
where the real restriction of `f` is `Lf`-smooth. The pointwise sum has nonempty minimizer
set `XStar` and finite optimal value `FOpt`. -/
class IsConvexCompositeSmoothMinimizationProblem
    (f g : E → EReal) (XStar : outParam (Set E)) (FOpt : outParam ℝ) (Lf : NNReal) : Prop
    where
  f_ne_bot : ∀ x, f x ≠ ⊥
  g_proper : IsProperExtendedRealFunction g
  f_closed : LowerSemicontinuous f
  g_closed : LowerSemicontinuous g
  f_convex : is_convex_function f
  g_convex : is_convex_function g
  g_effective_domain_subset_interior_f_effective_domain :
    effective_domain g ⊆ interior (effective_domain f)
  f_toReal_smooth_on_interior_effective_domain :
    is_l_smooth_on (fun x ↦ (f x).toReal) (interior (effective_domain f)) Lf
  optimal_set_eq :
    XStar = unconstrained_problem_solutions (f + g)
  optimal_set_nonempty : XStar.Nonempty
  optimal_value_isGLB :
    IsGLB (Set.range (f + g)) (FOpt : EReal)

/-- Convexity of `effective_domain f` is derived from convexity of `f`. -/
theorem IsConvexCompositeSmoothMinimizationProblem.f_effective_domain_convex
    {f g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
    (h : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf) :
    Convex ℝ (effective_domain f) :=
  effective_domain_convex_of_is_convex_function h.f_convex

/-- A convex composite smooth problem satisfies the composite smooth minimization assumptions, with
the convexity of `effective_domain f` recovered from `f_convex`. -/
theorem IsConvexCompositeSmoothMinimizationProblem.toIsCompositeSmoothMinimizationProblem
    {f g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
    (h : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf) :
    IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf := by
  refine
    { f_ne_bot := h.f_ne_bot
      g_proper := h.g_proper
      f_closed := h.f_closed
      g_closed := h.g_closed
      g_convex := h.g_convex
      f_effective_domain_convex := h.f_effective_domain_convex
      g_effective_domain_subset_interior_f_effective_domain :=
        h.g_effective_domain_subset_interior_f_effective_domain
      f_toReal_smooth_on_interior_effective_domain :=
        h.f_toReal_smooth_on_interior_effective_domain
      optimal_set_eq := h.optimal_set_eq
      optimal_set_nonempty := h.optimal_set_nonempty
      optimal_value_isGLB := h.optimal_value_isGLB }

/-- A convex composite smooth problem supplies the composite smooth problem on the same inputs. -/
instance IsConvexCompositeSmoothMinimizationProblem.instCompositeSmooth
    {f g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
    [h : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf] :
    IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf :=
  h.toIsCompositeSmoothMinimizationProblem

/-- The nonsmooth term of a convex composite smooth minimization problem yields a `Fact` witness
for lower semicontinuity. -/
theorem IsConvexCompositeSmoothMinimizationProblem.g_lowerSemicontinuousFact
    {f g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
    (h : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf) :
    Fact (LowerSemicontinuous g) :=
  ⟨h.g_closed⟩

/-- The nonsmooth term of a convex composite smooth minimization problem yields a `Fact` witness
for convexity. -/
theorem IsConvexCompositeSmoothMinimizationProblem.g_convexFact
    {f g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
    (h : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf) :
    Fact (is_convex_function g) :=
  ⟨h.g_convex⟩

/-- The smooth term of a convex composite smooth minimization problem yields a `Fact` witness for
convexity. -/
theorem IsConvexCompositeSmoothMinimizationProblem.f_convexFact
    {f g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
    (h : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf) :
    Fact (is_convex_function f) :=
  ⟨h.f_convex⟩

/-- Any point in the optimal set `XStar` attains the optimal value `FOpt` for the composite
objective. -/
theorem IsConvexCompositeSmoothMinimizationProblem.objective_eq_optimalValue_of_mem_optimalSet
    {f g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
    (h : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf)
    {x : E} (hx : x ∈ XStar) :
    (f + g) x = (FOpt : EReal) := by
  apply le_antisymm
  · exact h.optimal_value_isGLB.2 <| by
      rintro _ ⟨y, rfl⟩
      have hx_opt : x ∈ unconstrained_problem_solutions (f + g) := by
        simpa [h.optimal_set_eq] using hx
      exact (mem_unconstrained_problem_solutions_iff_forall_le.mp hx_opt) y
  · exact h.optimal_value_isGLB.1 ⟨x, rfl⟩

/-- Every optimizer of a convex composite smooth problem has finite nonsmooth value, so it
belongs to the effective domain of `g`. -/
theorem IsConvexCompositeSmoothMinimizationProblem.mem_effective_domain_g_of_mem_optimalSet
    {f g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
    (h : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf)
    {xStar : E} (hxStar : xStar ∈ XStar) :
    xStar ∈ effective_domain g := by
  have hmem : xStar ∈ effective_domain (fun x ↦ f x + g x) := by
    apply mem_effective_domain.mpr
    change (f + g) xStar < ⊤
    rw [h.objective_eq_optimalValue_of_mem_optimalSet hxStar]
    exact lt_top_iff_ne_top.mpr (EReal.coe_ne_top FOpt)
  rw [effective_domain_add_eq_inter h.f_ne_bot h.g_proper.ne_bot] at hmem
  exact hmem.2

/-- The fast proximal-gradient assumptions require a proper, lower semicontinuous and convex
regularizer `g` and a convex, globally `Lf`-smooth real-valued term `f`. The pointwise sum of
the extended-real lift of `f` and `g` has nonempty minimizer set `XStar` and a real optimal
value `FOpt`, whose extended-real coercion is the greatest lower bound of the objective range. -/
class IsFastProximalGradientProblem
    (f : E → ℝ) (g : E → EReal) (XStar : outParam (Set E)) (FOpt : outParam ℝ)
    (Lf : outParam NNReal) : Prop where
  g_proper : IsProperExtendedRealFunction g
  g_closed : LowerSemicontinuous g
  g_convex : is_convex_function g
  f_convex : ConvexOn ℝ Set.univ f
  f_smooth : is_l_smooth_on f Set.univ Lf
  optimal_set_eq :
    XStar = unconstrained_problem_solutions (f.toEReal + g)
  optimal_set_nonempty : XStar.Nonempty
  optimal_value_isGLB :
    IsGLB (Set.range (f.toEReal + g)) (FOpt : EReal)

/-- The extended-real lift of the real-valued smooth term never attains negative infinity. -/
theorem IsFastProximalGradientProblem.toEReal_ne_bot
    {f : E → ℝ} {g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
    (_h : IsFastProximalGradientProblem f g XStar FOpt Lf) :
    ∀ x, f.toEReal x ≠ ⊥ := by
  -- The canonical `EReal` lift of a real-valued function is always finite.
  intro x
  simp [Function.toEReal]

/-- Global smoothness makes the `EReal` lift of `f` lower
semicontinuous. -/
theorem IsFastProximalGradientProblem.toEReal_lowerSemicontinuous
    {f : E → ℝ} {g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
    (h : IsFastProximalGradientProblem f g XStar FOpt Lf) :
    LowerSemicontinuous f.toEReal := by
  -- Global smoothness on `Set.univ` gives differentiability, hence continuity, everywhere.
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.2 ?_
    intro x
    exact (h.f_smooth.1 x (by simp)).continuousAt
  -- Continuous real-valued maps are lower semicontinuous after coercion to `EReal`.
  exact Function.toEReal_lowerSemicontinuous_of_continuous hcont

/-- Convexity of the real-valued smooth term passes to its `EReal`
lift. -/
theorem IsFastProximalGradientProblem.toEReal_convex
    {f : E → ℝ} {g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
    (h : IsFastProximalGradientProblem f g XStar FOpt Lf) :
    is_convex_function f.toEReal := by
  -- The coercion lemma transports convexity from `f` to `f.toEReal`.
  exact Function.toEReal_isConvexFunction h.f_convex

/-- Every effective point of `g` lies in the interior of the full
effective domain of `f.toEReal`. -/
theorem IsFastProximalGradientProblem.g_effective_domain_subset_interior_toEReal_effective_domain
    {f : E → ℝ} {g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
    (_h : IsFastProximalGradientProblem f g XStar FOpt Lf) :
    effective_domain g ⊆ interior (effective_domain f.toEReal) := by
  -- The `EReal` lift of a real-valued function has effective domain `Set.univ`.
  intro x hx
  simp [effective_domain, Function.toEReal]

/-- The real restriction of the extended-real lift of `f` is `Lf`-smooth on the interior of
its effective domain, which is all of `E` because the lift is finite everywhere. -/
theorem IsFastProximalGradientProblem.toEReal_smooth_on_interior_effective_domain
    {f : E → ℝ} {g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
    (h : IsFastProximalGradientProblem f g XStar FOpt Lf) :
    is_l_smooth_on (fun x ↦ (f.toEReal x).toReal) (interior (effective_domain f.toEReal)) Lf := by
  -- The lifted function is finite everywhere, so its `toReal` is just `f` on `Set.univ`.
  simpa [effective_domain, Function.toEReal] using h.f_smooth

/-- A fast proximal-gradient problem yields a convex composite smooth minimization problem
after coercing the real-valued smooth term to `EReal` and retaining the regularizer, minimizers,
optimal value and smoothness bound. -/
theorem IsFastProximalGradientProblem.toIsConvexCompositeSmoothMinimizationProblem
    {f : E → ℝ} {g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
    (h : IsFastProximalGradientProblem f g XStar FOpt Lf) :
    IsConvexCompositeSmoothMinimizationProblem f.toEReal g XStar FOpt Lf := by
  -- Package the derived `f.toEReal` facts with the stored `g`-side and optimizer data.
  refine
    { f_ne_bot := h.toEReal_ne_bot
      g_proper := h.g_proper
      f_closed := h.toEReal_lowerSemicontinuous
      g_closed := h.g_closed
      f_convex := h.toEReal_convex
      g_convex := h.g_convex
      g_effective_domain_subset_interior_f_effective_domain :=
        h.g_effective_domain_subset_interior_toEReal_effective_domain
      f_toReal_smooth_on_interior_effective_domain :=
        h.toEReal_smooth_on_interior_effective_domain
      optimal_set_eq := h.optimal_set_eq
      optimal_set_nonempty := h.optimal_set_nonempty
      optimal_value_isGLB := h.optimal_value_isGLB }

/-- The extended-real lift of the smooth term of a fast proximal-gradient problem gives a
convex composite smooth minimization problem with the same regularizer and optimal data. -/
instance IsFastProximalGradientProblem.instConvexCompositeSmooth
    {f : E → ℝ} {g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
    [h : IsFastProximalGradientProblem f g XStar FOpt Lf] :
    IsConvexCompositeSmoothMinimizationProblem f.toEReal g XStar FOpt Lf :=
  h.toIsConvexCompositeSmoothMinimizationProblem

/-- A fast proximal-gradient problem satisfies the composite smooth minimization assumptions
after coercing the real-valued smooth term to `EReal`. -/
theorem IsFastProximalGradientProblem.toIsCompositeSmoothMinimizationProblem
    {f : E → ℝ} {g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
    (h : IsFastProximalGradientProblem f g XStar FOpt Lf) :
    IsCompositeSmoothMinimizationProblem f.toEReal g XStar FOpt Lf :=
  h.toIsConvexCompositeSmoothMinimizationProblem.toIsCompositeSmoothMinimizationProblem

/-- In a fast proximal-gradient problem, the nonsmooth term `g` is proper. -/
theorem instIsProperExtendedRealFunctionRightOfIsFastProximalGradientProblem
    {f : E → ℝ} {g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
    (h : IsFastProximalGradientProblem f g XStar FOpt Lf) :
    IsProperExtendedRealFunction g :=
  h.g_proper

/-- In a fast proximal-gradient problem, the nonsmooth term `g` is lower semicontinuous. -/
theorem instFactLowerSemicontinuousRightOfIsFastProximalGradientProblem
    {f : E → ℝ} {g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
    (h : IsFastProximalGradientProblem f g XStar FOpt Lf) :
    Fact (LowerSemicontinuous g) :=
  ⟨h.g_closed⟩

/-- In a fast proximal-gradient problem, the nonsmooth term `g` is convex. -/
theorem instFactIsConvexFunctionRightOfIsFastProximalGradientProblem
    {f : E → ℝ} {g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
    (h : IsFastProximalGradientProblem f g XStar FOpt Lf) :
    Fact (is_convex_function g) :=
  ⟨h.g_convex⟩

namespace IsFastProximalGradientProblem

/-- For the zero regularizer, the optimal set of a fast proximal-gradient problem is the
unconstrained solution set of the real-valued objective `f`. -/
theorem optimal_set_eq_unconstrained_problem_solutions
    {f : E → ℝ} {XStar : Set E} {fOpt : ℝ} {Lf : NNReal}
    (h : IsFastProximalGradientProblem f (0 : E → EReal) XStar fOpt Lf) :
    XStar = unconstrained_problem_solutions f := by
  ext x
  rw [h.optimal_set_eq, mem_unconstrained_problem_solutions_iff_forall_le,
    mem_unconstrained_problem_solutions_iff_forall_le]
  simp [Pi.add_apply]

/-- For the zero regularizer, the optimal set of a fast proximal-gradient problem is exactly
the set of global minimizers of `f`. -/
theorem optimal_set_eq_global_minimizers
    {f : E → ℝ} {XStar : Set E} {fOpt : ℝ} {Lf : NNReal}
    (h : IsFastProximalGradientProblem f (0 : E → EReal) XStar fOpt Lf) :
    XStar = {x | IsMinOn f Set.univ x} := by
  rw [optimal_set_eq_unconstrained_problem_solutions h]
  ext x
  exact mem_unconstrained_problem_solutions_iff

/-- For the zero regularizer, the optimal value of a fast proximal-gradient problem is the
greatest lower bound of the real-valued objective range. -/
theorem optimal_value_isGLB_range
    {f : E → ℝ} {XStar : Set E} {fOpt : ℝ} {Lf : NNReal}
    (h : IsFastProximalGradientProblem f (0 : E → EReal) XStar fOpt Lf) :
    IsGLB (Set.range f) fOpt := by
  constructor
  · rintro _ ⟨x, rfl⟩
    exact EReal.coe_le_coe_iff.mp <|
      h.optimal_value_isGLB.1 ⟨x, by simp [Pi.add_apply]⟩
  · intro b hb
    exact EReal.coe_le_coe_iff.mp <|
      h.optimal_value_isGLB.2 <| by
        rintro _ ⟨x, rfl⟩
        simpa [Pi.add_apply] using
          (EReal.coe_le_coe_iff.mpr (hb ⟨x, rfl⟩))

/-- With zero regularizer, each member of the optimal set `XStar` attains the real
optimal value `fOpt` of the objective `f`. -/
theorem optimal_value_eq_of_mem_optimal_set
    {f : E → ℝ} {XStar : Set E} {fOpt : ℝ} {Lf : NNReal}
    [hfast : IsFastProximalGradientProblem f (0 : E → EReal) XStar fOpt Lf]
    {xStar : E} (hxStar : xStar ∈ XStar) :
    f xStar = fOpt := by
  have hmin : IsMinOn f Set.univ xStar := by
    rwa [optimal_set_eq_global_minimizers hfast] at hxStar
  have hglb := optimal_value_isGLB_range hfast
  apply le_antisymm
  · apply hglb.2
    rintro _ ⟨y, rfl⟩
    exact isMinOn_univ_iff.mp hmin y
  · exact hglb.1 ⟨xStar, rfl⟩

end IsFastProximalGradientProblem

/-- The real-valued objective `f` is globally convex and `Lf`-smooth, with nonempty
minimizer set `XStar` and optimal value `fOpt`. For each positive objective level `α`,
some positive radius bounds the distance to `XStar` uniformly over all `x` with
`f x ≤ α`. The convexity, smoothness, and optimal data are inherited from the fast
proximal-gradient assumptions with zero regularizer. -/
class IsSublevelDistanceBoundedSmoothConvexProblem
    (f : E → ℝ) (XStar : outParam (Set E)) (fOpt : outParam ℝ) (Lf : outParam NNReal) : Prop
    extends IsFastProximalGradientProblem f (0 : E → EReal) XStar fOpt Lf where
  bounded_sublevel_distance_to_optimal_set (α : PosReal) :
    ∃ Rα : PosReal, ∀ ⦃x : E⦄, f x ≤ α → Metric.infDist x XStar ≤ Rα

/-- The real-valued objective of a sublevel-distance-bounded smooth convex problem is
convex on the whole space. -/
instance IsSublevelDistanceBoundedSmoothConvexProblem.instConvexFact
    {f : E → ℝ} {XStar : Set E} {fOpt : ℝ} {Lf : NNReal}
    [h : IsSublevelDistanceBoundedSmoothConvexProblem f XStar fOpt Lf] :
    Fact (ConvexOn ℝ Set.univ f) :=
  ⟨h.f_convex⟩

end

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

namespace IsConvexCompositeSmoothMinimizationProblem

/-- The proximal-gradient residual at parameter `L` for the real-valued smooth term `f`
and the extended-real-valued term `g`, using the regularity witnesses of the problem. -/
abbrev gradientMapping
    {f : E → ℝ} {g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
    (hproblem : IsConvexCompositeSmoothMinimizationProblem f.toEReal g XStar FOpt Lf)
    (L : PosReal) : E → E :=
  @prox_gradient_mapping E _ _ _ f g hproblem.g_proper hproblem.g_lowerSemicontinuousFact
    hproblem.g_convexFact L

end IsConvexCompositeSmoothMinimizationProblem

end

section

open scoped Gradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f : E → ℝ} {g : E → EReal}
variable {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}

namespace IsFastProximalGradientProblem

/-- In a fast proximal-gradient problem, if procedure B3 with seed `s` and multiplier `η`
generates the curvatures, each accepted curvature lies between `s` and
`max {η L_f, s}`, where `L_f` is the global smoothness constant of `f`. -/
theorem uses_backtracking_procedure_B3_rule_stepsize_bounds
    (hproblem : IsFastProximalGradientProblem f g XStar FOpt Lf)
    {y : ℕ → E} {L : ℕ → PosReal}
    (s : PosReal) (η : ProximalGradientBacktrackingGrowthFactor)
    (hrule :
      @uses_backtracking_procedure_B3_rule E _ _ _ f g
        (instIsProperExtendedRealFunctionRightOfIsFastProximalGradientProblem hproblem)
        (instFactLowerSemicontinuousRightOfIsFastProximalGradientProblem hproblem)
        (instFactIsConvexFunctionRightOfIsFastProximalGradientProblem hproblem)
        y L s η)
    (k : ℕ) :
    (s : ℝ) ≤ (L k : ℝ) ∧
      (L k : ℝ) ≤ max ((η : ℝ) * (Lf : ℝ)) (s : ℝ) :=
  _root_.uses_backtracking_procedure_B3_rule_stepsize_bounds
    (hg_proper := instIsProperExtendedRealFunctionRightOfIsFastProximalGradientProblem hproblem)
    (hg_closed := instFactLowerSemicontinuousRightOfIsFastProximalGradientProblem hproblem)
    (hg_convex := instFactIsConvexFunctionRightOfIsFastProximalGradientProblem hproblem)
    hproblem.f_smooth hproblem.f_convex s η hrule k

variable [hproblem : IsFastProximalGradientProblem f g XStar FOpt Lf]

/-- The proximal-gradient point `T[L; f, g] y` formed using the properness, lower
semicontinuity and convexity of the regularizer supplied by `hproblem`. -/
abbrev proxPoint
    (hproblem : IsFastProximalGradientProblem f g XStar FOpt Lf)
    (L : PosReal) (y : E) : E :=
  @prox_gradient_operator E _ _ _ f g
    hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ L y

/-- The constant-or-B3 curvature rule along `y` with rate factor `α`, using the
regularizer assumptions of the fast proximal-gradient problem. -/
abbrev SublinearRateStepsizeRule
    (hproblem : IsFastProximalGradientProblem f g XStar FOpt Lf)
    (y : ℕ → E) (L : ℕ → PosReal) (α : ℝ) : Prop :=
  fast_proximal_gradient_sublinear_rate_stepsize_rule f g Lf
    (hg_proper := hproblem.g_proper) (hg_closed := ⟨hproblem.g_closed⟩)
    (hg_convex := ⟨hproblem.g_convex⟩) y L α

/-- The constant-or-B3 rule for a fast proximal-gradient problem implies that
its smoothness constant `L_f` is positive. -/
theorem sublinearRateStepsizeRule_lf_pos
    {y : ℕ → E} {L : ℕ → PosReal} {α : ℝ}
    (hrule : hproblem.SublinearRateStepsizeRule y L α) :
    0 < (Lf : ℝ) :=
  fast_proximal_gradient_sublinear_rate_stepsize_rule_lf_pos f g Lf
    (hg_proper := hproblem.g_proper) (hg_closed := ⟨hproblem.g_closed⟩)
    (hg_convex := ⟨hproblem.g_convex⟩) hrule

/-- The constant-or-B3 rule for a fast proximal-gradient problem ensures the quadratic
upper-model inequality at each point `y^k` for the corresponding proximal-gradient point. -/
theorem sublinearRateStepsizeRule_accepts
    {α : ℝ} {y : ℕ → E} {L : ℕ → PosReal}
    (hrule : hproblem.SublinearRateStepsizeRule y L α)
    (k : ℕ) :
    let xNext := hproblem.proxPoint (L k) (y k)
    f xNext ≤
      f (y k) +
        inner ℝ (∇ f (y k)) (xNext - y k) +
        ((L k : ℝ) / 2) * ‖xNext - y k‖ ^ (2 : ℕ) :=
  fast_proximal_gradient_sublinear_rate_stepsize_rule_accepts f g Lf
    (hg_proper := hproblem.g_proper) (hg_closed := ⟨hproblem.g_closed⟩)
    (hg_convex := ⟨hproblem.g_convex⟩) hproblem.f_smooth hrule k

end IsFastProximalGradientProblem

end

/-- Every point in the optimal set of a fast proximal-gradient problem attains the
composite objective value. -/
lemma vfista_objective_eq_optimal_value_of_mem_optimal_set
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : PosReal}
    (hfast : IsFastProximalGradientProblem f g XStar FOpt (PosReal.toNNReal Lf))
    {x : E} (hx : x ∈ XStar) :
    (f.toEReal + g) x = (FOpt : EReal) :=
  hfast.toIsConvexCompositeSmoothMinimizationProblem.objective_eq_optimalValue_of_mem_optimalSet hx

section

open scoped Gradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {f g : E → EReal} {Lf : NNReal}

/-- At a differentiable point `xBase` in the effective domain of the convex smooth summand,
the gradient of its real restriction gives an affine lower bound at each feasible point `y`. -/
theorem IsConvexCompositeSmoothMinimizationProblem.f_toReal_firstOrder
    {XStar : Set E} {FOpt : ℝ}
    (h : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf)
    {xBase y : E}
    (hxBase : xBase ∈ effective_domain f)
    (hxDiff : DifferentiableAt ℝ (fun z ↦ (f z).toReal) xBase)
    (hy : y ∈ effective_domain f) :
    (f y).toReal ≥ (f xBase).toReal +
      inner ℝ (∇ (fun z ↦ (f z).toReal) xBase) (y - xBase) := by
  have hconv := convexOn_toReal_of_is_convex_function h.f_convex (fun z _ ↦ h.f_ne_bot z)
  have hsupport := hconv.firstOrder_of_hasFDerivAt hxDiff.hasFDerivAt hxBase hy
  rw [HasGradientAt.fderiv_apply hxDiff.hasGradientAt] at hsupport
  exact hsupport

namespace IsCompositeSmoothMinimizationProblem

/-- A composite smooth minimization problem supplies the regularity of `g` for the
constant-or-B2 stepsize rule. -/
abbrev ConstantOrBacktrackingB2StepsizeRule
    {XStar : Set E} {FOpt : ℝ}
    (hproblem : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf)
    (x : ℕ → E) (L : ℕ → PosReal)
    (htraj : is_proximal_gradient_trajectory f g x L) : Prop :=
  ProximalGradient.ConstantOrB2Rule f g Lf
    (hg_proper := hproblem.g_proper) (hg_closed := ⟨hproblem.g_closed⟩)
    (hg_convex := ⟨hproblem.g_convex⟩) x L htraj

/-- The sublinear-rate stepsize rule with factor `α` for a composite smooth minimization problem,
using the properness, lower semicontinuity and convexity of `g` supplied by the problem. -/
abbrev SublinearRateStepsizeRule
    {XStar : Set E} {FOpt : ℝ}
    (hproblem : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf)
    (x : ℕ → E) (L : ℕ → PosReal)
    (htraj : is_proximal_gradient_trajectory f g x L)
    (α : ℝ) : Prop :=
  ProximalGradient.SublinearRateRule
    f g Lf hproblem.g_proper hproblem.g_closed hproblem.g_convex x L htraj α

/-- For a composite smooth minimization problem, forgetting the rate factor `α` gives the
constant-or-B2 stepsize rule. -/
theorem sublinearRateStepsizeRule_constantOrBacktrackingB2
    {XStar : Set E} {FOpt : ℝ}
    {hproblem : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf}
    {x : ℕ → E} {L : ℕ → PosReal}
    {htraj : is_proximal_gradient_trajectory f g x L}
    {α : ℝ}
    (hrule : hproblem.SublinearRateStepsizeRule x L htraj α) :
    hproblem.ConstantOrBacktrackingB2StepsizeRule x L htraj := by
  have hraw :
      ProximalGradient.SublinearRateRule
        f g Lf hproblem.g_proper hproblem.g_closed hproblem.g_convex x L htraj α := by
    simpa [SublinearRateStepsizeRule] using hrule
  simpa [SublinearRateStepsizeRule, ConstantOrBacktrackingB2StepsizeRule] using
    ProximalGradient.SublinearRateRule.constant_or_b2
      f g Lf hproblem.g_proper hproblem.g_closed hproblem.g_convex htraj hraw

/-- A sublinear-rate stepsize rule for a composite smooth minimization problem implies
that `L_f` is positive. -/
theorem sublinearRateStepsizeRule_lf_pos
    {XStar : Set E} {FOpt : ℝ}
    {hproblem : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf}
    {x : ℕ → E} {L : ℕ → PosReal}
    {htraj : is_proximal_gradient_trajectory f g x L}
    {α : ℝ}
    (hrule : hproblem.SublinearRateStepsizeRule x L htraj α) :
    0 < (Lf : ℝ) := by
  simpa [SublinearRateStepsizeRule] using
    ProximalGradient.SublinearRateRule.lf_pos
      f g Lf hproblem.g_proper hproblem.g_closed hproblem.g_convex htraj hrule

/-- A sublinear-rate stepsize rule for a composite smooth minimization problem implies
that the rate factor `α` is positive. -/
theorem sublinearRateStepsizeRule_alpha_pos
    {XStar : Set E} {FOpt : ℝ}
    {hproblem : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf}
    {x : ℕ → E} {L : ℕ → PosReal}
    {htraj : is_proximal_gradient_trajectory f g x L}
    {α : ℝ}
    (hrule : hproblem.SublinearRateStepsizeRule x L htraj α) :
    0 < α := by
  simpa [SublinearRateStepsizeRule] using
    ProximalGradient.SublinearRateRule.alpha_pos
      f g Lf hproblem.g_proper hproblem.g_closed hproblem.g_convex htraj hrule

end IsCompositeSmoothMinimizationProblem

namespace IsConvexCompositeSmoothMinimizationProblem

/-- The constant-or-B2 stepsize rule for a convex composite smooth minimization problem,
viewed as a composite smooth minimization problem. -/
abbrev ConstantOrBacktrackingB2StepsizeRule
    {XStar : Set E} {FOpt : ℝ}
    (hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf)
    (x : ℕ → E) (L : ℕ → PosReal)
    (htraj : is_proximal_gradient_trajectory f g x L) : Prop :=
  hproblem.toIsCompositeSmoothMinimizationProblem.ConstantOrBacktrackingB2StepsizeRule x L htraj

/-- The sublinear-rate stepsize rule with factor `α` for a convex composite smooth
minimization problem, viewed as a composite smooth minimization problem. -/
abbrev SublinearRateStepsizeRule
    {XStar : Set E} {FOpt : ℝ}
    (hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf)
    (x : ℕ → E) (L : ℕ → PosReal)
    (htraj : is_proximal_gradient_trajectory f g x L)
    (α : ℝ) : Prop :=
  hproblem.toIsCompositeSmoothMinimizationProblem.SublinearRateStepsizeRule x L htraj α

/-- For a convex composite smooth minimization problem, forgetting the rate factor `α`
gives the constant-or-B2 stepsize rule. -/
theorem sublinearRateStepsizeRule_constantOrBacktrackingB2
    {XStar : Set E} {FOpt : ℝ}
    {hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf}
    {x : ℕ → E} {L : ℕ → PosReal}
    {htraj : is_proximal_gradient_trajectory f g x L}
    {α : ℝ}
    (hrule : hproblem.SublinearRateStepsizeRule x L htraj α) :
    hproblem.ConstantOrBacktrackingB2StepsizeRule x L htraj := by
  let hbase := hproblem.toIsCompositeSmoothMinimizationProblem
  have hbase_rule : hbase.SublinearRateStepsizeRule x L htraj α := by
    simpa [SublinearRateStepsizeRule] using hrule
  simpa [SublinearRateStepsizeRule, ConstantOrBacktrackingB2StepsizeRule] using
    (IsCompositeSmoothMinimizationProblem.sublinearRateStepsizeRule_constantOrBacktrackingB2
      hbase_rule)

/-- A sublinear-rate stepsize rule for a convex composite smooth minimization problem
implies that `L_f` is positive. -/
theorem sublinearRateStepsizeRule_lf_pos
    {XStar : Set E} {FOpt : ℝ}
    {hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf}
    {x : ℕ → E} {L : ℕ → PosReal}
    {htraj : is_proximal_gradient_trajectory f g x L}
    {α : ℝ}
    (hrule : hproblem.SublinearRateStepsizeRule x L htraj α) :
    0 < (Lf : ℝ) := by
  let hbase := hproblem.toIsCompositeSmoothMinimizationProblem
  have hbase_rule : hbase.SublinearRateStepsizeRule x L htraj α := by
    simpa [SublinearRateStepsizeRule] using hrule
  simpa [SublinearRateStepsizeRule] using
    (IsCompositeSmoothMinimizationProblem.sublinearRateStepsizeRule_lf_pos hbase_rule)

/-- A sublinear-rate stepsize rule for a convex composite smooth minimization problem
implies that the rate factor `α` is positive. -/
theorem sublinearRateStepsizeRule_alpha_pos
    {XStar : Set E} {FOpt : ℝ}
    {hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf}
    {x : ℕ → E} {L : ℕ → PosReal}
    {htraj : is_proximal_gradient_trajectory f g x L}
    {α : ℝ}
    (hrule : hproblem.SublinearRateStepsizeRule x L htraj α) :
    0 < α := by
  let hbase := hproblem.toIsCompositeSmoothMinimizationProblem
  have hbase_rule : hbase.SublinearRateStepsizeRule x L htraj α := by
    simpa [SublinearRateStepsizeRule] using hrule
  simpa [SublinearRateStepsizeRule] using
    (IsCompositeSmoothMinimizationProblem.sublinearRateStepsizeRule_alpha_pos hbase_rule)

/-- The positive curvature `α L_f` for the gradient mapping of a convex composite smooth
minimization problem with a sublinear-rate stepsize rule of factor `α`. -/
def sublinearRateResidualStepsize
    {XStar : Set E} {FOpt : ℝ}
    (hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf)
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L)
    (α : ℝ)
    (hrule : hproblem.SublinearRateStepsizeRule x L htraj α) : PosReal :=
  ⟨α * (Lf : ℝ),
    mul_pos
      (hproblem.sublinearRateStepsizeRule_alpha_pos hrule)
      (hproblem.sublinearRateStepsizeRule_lf_pos hrule)⟩

/-- The positive residual curvature for rate factor `α` coerces to `α L_f`. -/
@[simp] theorem coe_sublinearRateResidualStepsize
    {XStar : Set E} {FOpt : ℝ}
    {hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf}
    {x : ℕ → E} {L : ℕ → PosReal}
    {htraj : is_proximal_gradient_trajectory f g x L}
    {α : ℝ}
    (hrule : hproblem.SublinearRateStepsizeRule x L htraj α) :
    ((hproblem.sublinearRateResidualStepsize htraj α hrule : PosReal) : ℝ) =
      α * (Lf : ℝ) :=
  rfl

/-- On a complete inner product space, the constant-or-B2 stepsize rule for a convex
composite smooth problem gives a quadratic upper model for `f` at every realized successor. -/
theorem upper_model_of_constantOrBacktrackingB2Rule
    {XStar : Set E} {FOpt : ℝ}
    [hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf]
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.ConstantOrBacktrackingB2StepsizeRule x L htraj)
    (k : ℕ) :
    f (x (k + 1)) ≤
      (((f (x k)).toReal +
          inner ℝ (∇ (fun y ↦ (f y).toReal) (x k)) (x (k + 1) - x k) +
          ((L k : ℝ) / 2) * ‖x (k + 1) - x k‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  exact ProximalGradient.ConstantOrB2Rule.upper_model
    (hg_proper := hproblem.g_proper)
    (hg_closed := hproblem.g_lowerSemicontinuousFact)
    (hg_convex := hproblem.g_convexFact)
    hproblem.f_effective_domain_convex
    hproblem.g_effective_domain_subset_interior_f_effective_domain
    hproblem.f_toReal_smooth_on_interior_effective_domain
    htraj hrule k

end IsConvexCompositeSmoothMinimizationProblem

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f : E → ℝ} {g : E → EReal} {Lf : NNReal}
variable {x : ℕ → E} {L : ℕ → PosReal}
variable {XStar : Set E} {FOpt : ℝ}

namespace IsConvexCompositeSmoothMinimizationProblem

/-- For an exact constant schedule `L k = Lf`, the residual curvature of a convex
composite smooth problem at rate factor one is the positive curvature supplied by the schedule. -/
theorem sublinearRateResidualStepsize_one_eq
    [hproblem : IsConvexCompositeSmoothMinimizationProblem f.toEReal g XStar FOpt Lf]
    (htraj : is_proximal_gradient_trajectory f.toEReal g x L)
    (hLconst : uses_proximal_gradient_Lf_stepsize_rule Lf L)
    (hruleConst : hproblem.SublinearRateStepsizeRule x L htraj 1) :
    hproblem.sublinearRateResidualStepsize htraj 1 hruleConst = hLconst.stepsize := by
  apply Subtype.ext
  calc
    (hproblem.sublinearRateResidualStepsize htraj 1 hruleConst : ℝ) =
        1 * (Lf : ℝ) := coe_sublinearRateResidualStepsize hruleConst
    _ = (Lf : ℝ) := one_mul _
    _ = (hLconst.stepsize : ℝ) := (uses_proximal_gradient_Lf_stepsize_rule.coe_stepsize hLconst).symm

end IsConvexCompositeSmoothMinimizationProblem

end

section

open scoped Gradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}

namespace IsConvexCompositeSmoothMinimizationProblem

/-- The constant schedule uses curvature `Lf` at every iteration and factor `α = 1`.
The B2 schedule uses the least accepted geometric trial from seed `s` at index zero
and the previous curvature thereafter, with `Lf > 0` and `α = max {η, s / Lf}`. -/
abbrev SourceSublinearRateStepsizeRule
    {XStar : Set E} {FOpt : ℝ}
    (hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf)
    (x : ℕ → E) (L : ℕ → PosReal)
    (htraj : is_proximal_gradient_trajectory f g x L)
    (α : ℝ) : Prop :=
  (α = 1 ∧ uses_proximal_gradient_Lf_stepsize_rule Lf L) ∨
    ∃ _ : 0 < (Lf : ℝ), ∃ s : PosReal, ∃ η : ProximalGradientBacktrackingGrowthFactor,
      α = max (η : ℝ) ((s : ℝ) / (Lf : ℝ)) ∧
        @uses_proximal_gradient_backtracking_B2_rule E _ _ _ f g
          hproblem.g_proper hproblem.g_lowerSemicontinuousFact hproblem.g_convexFact x L htraj s η

end IsConvexCompositeSmoothMinimizationProblem

variable [hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf]
variable {α : ℝ} {x : ℕ → E} {L : ℕ → PosReal} {xStar : E}

include hproblem

/-- On the effective domain of `g`, the pointwise sum of the objective terms equals
the coercion of the sum of their real values. -/
lemma IsConvexCompositeSmoothMinimizationProblem.add_apply_eq_coe_toReal_add_of_mem_effective_domain_g
    {xPoint : E} (hxPoint : xPoint ∈ effective_domain g) :
    (f + g) xPoint = ((((f xPoint).toReal + (g xPoint).toReal : ℝ)) : EReal) := by
  have hfxPoint : xPoint ∈ effective_domain f := by
    exact
      interior_subset
        (hproblem.g_effective_domain_subset_interior_f_effective_domain hxPoint)
  have hfx_val :
      f xPoint = ((((f xPoint).toReal : ℝ)) : EReal) := by
    exact
      (EReal.coe_toReal (mem_effective_domain.mp hfxPoint).ne (hproblem.f_ne_bot xPoint)).symm
  have hgx_val :
      g xPoint = ((((g xPoint).toReal : ℝ)) : EReal) := by
    exact
      (EReal.coe_toReal (mem_effective_domain.mp hxPoint).ne
        (hproblem.g_proper.ne_bot xPoint)).symm
  -- Once both summands are finite, the composite objective is the cast of the real sum.
  rw [Pi.add_apply, hfx_val, hgx_val]
  simp [EReal.coe_add]

/-- On the effective domain of `g`, the extended-real gap to the optimal value `FOpt`
equals the coercion of the corresponding real difference. -/
lemma objectiveMinusFOpt_eq_coe_sub_toReal_of_memEffectiveDomainG
    {xPoint : E} (hxPoint : xPoint ∈ effective_domain g) :
    (((((f + g) xPoint).toReal - FOpt : ℝ) : EReal)) =
      (f + g) xPoint - (FOpt : EReal) := by
  have hxPoint_val :
      (f + g) xPoint = ((((f xPoint).toReal + (g xPoint).toReal : ℝ)) : EReal) :=
    IsConvexCompositeSmoothMinimizationProblem.add_apply_eq_coe_toReal_add_of_mem_effective_domain_g
      (hproblem := hproblem)
      hxPoint
  have hxPoint_toReal :
      ((f + g) xPoint).toReal = (f xPoint).toReal + (g xPoint).toReal := by
    rw [hxPoint_val]
    simpa using EReal.toReal_coe ((f xPoint).toReal + (g xPoint).toReal)
  -- Rewrite the finite objective value through its real representative before subtracting `FOpt`.
  rw [hxPoint_toReal, hxPoint_val]
  simp [EReal.coe_sub]

/-- On the effective domain of `g`, the real value of the composite objective is at least
the optimal value `FOpt`. -/
lemma toReal_ge_FOpt_of_memEffectiveDomainG
    {xPoint : E} (hxPoint : xPoint ∈ effective_domain g) :
    FOpt ≤ ((f + g) xPoint).toReal := by
  have hxPoint_val :
      (f + g) xPoint = ((((f xPoint).toReal + (g xPoint).toReal : ℝ)) : EReal) :=
    IsConvexCompositeSmoothMinimizationProblem.add_apply_eq_coe_toReal_add_of_mem_effective_domain_g
      (hproblem := hproblem)
      hxPoint
  have hxPoint_toReal :
      ((f + g) xPoint).toReal = (f xPoint).toReal + (g xPoint).toReal := by
    rw [hxPoint_val]
    simpa using EReal.toReal_coe ((f xPoint).toReal + (g xPoint).toReal)
  have hxPoint_finite :
      ((((f + g) xPoint).toReal : ℝ) : EReal) = (f + g) xPoint := by
    rw [hxPoint_toReal, hxPoint_val]
  have hlower : (FOpt : EReal) ≤ (f + g) xPoint := hproblem.optimal_value_isGLB.1 ⟨xPoint, rfl⟩
  -- Once the feasible objective value is known to be finite, the `EReal` lower bound reads as a
  -- plain real inequality.
  rw [← hxPoint_finite] at hlower
  exact EReal.coe_le_coe_iff.mp hlower

/-- The constant or least-accepted B2 schedule implies the sublinear-rate upper-model rule
with the same factor `α`. -/
lemma sourceSublinearRateRule_sublinearRateStepsizeRule
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.SourceSublinearRateStepsizeRule x L htraj α) :
    hproblem.SublinearRateStepsizeRule x L htraj α := by
  rcases hrule with ⟨hα, hLf_rule⟩ | ⟨hLf, s, η, hα, hB2⟩
  · exact Or.inl ⟨hα, hLf_rule⟩
  · refine Or.inr ?_
    refine ⟨hLf, s, η, hα, ?_⟩
    exact
      @uses_proximal_gradient_backtracking_B2_rule_upperModel E _ _ _ f g
        hproblem.g_proper hproblem.g_lowerSemicontinuousFact hproblem.g_convexFact
        hproblem.f_ne_bot x L htraj s η hB2

/-- Forgetting the factor of a constant or least-accepted B2 schedule gives the
constant-or-B2 upper-model rule. -/
lemma sourceSublinearRateRule_constantOrBacktrackingB2
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.SourceSublinearRateStepsizeRule x L htraj α) :
    hproblem.ConstantOrBacktrackingB2StepsizeRule x L htraj := by
  exact
    hproblem.sublinearRateStepsizeRule_constantOrBacktrackingB2
      (sourceSublinearRateRule_sublinearRateStepsizeRule htraj hrule)

/-- Under the constant or least-accepted B2 schedule with factor `α`, each curvature
`L n` is at most `α * Lf`. -/
lemma sourceSublinearRateRule_stepsizeBound
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.SourceSublinearRateStepsizeRule x L htraj α) :
    ∀ n, (L n : ℝ) ≤ α * (Lf : ℝ) := by
  intro n
  rcases hrule with ⟨hα, hLf_rule⟩ | ⟨hLf_pos, s, η, hα, hB2⟩
  · -- In the constant branch, the stepsize rule is exactly `L_n = L_f`.
    rw [hα, hLf_rule n]
    simpa using (le_rfl : (Lf : ℝ) ≤ (Lf : ℝ))
  · -- In the B2 branch, combine the global B2 bound with `α = max {η, s / L_f}`.
    rcases
        @proximal_gradient_backtracking_B2_stepsize_bounds E _ _ _ f g Lf
          hproblem.g_proper hproblem.g_lowerSemicontinuousFact hproblem.g_convexFact
          hproblem.f_ne_bot
          hproblem.f_effective_domain_convex
          hproblem.g_effective_domain_subset_interior_f_effective_domain
          hproblem.f_toReal_smooth_on_interior_effective_domain
          x L htraj
          s
          η
          hB2
          n with
      ⟨_, hL_upper⟩
    have hη_upper : (η : ℝ) * (Lf : ℝ) ≤ α * (Lf : ℝ) := by
      rw [hα]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hLf_pos)
    have hs_upper : (s : ℝ) ≤ α * (Lf : ℝ) := by
      rw [hα]
      exact (div_le_iff₀ hLf_pos).1 (le_max_right _ _)
    have hmax_upper : max ((η : ℝ) * (Lf : ℝ)) (s : ℝ) ≤ α * (Lf : ℝ) := by
      exact max_le hη_upper hs_upper
    exact le_trans hL_upper hmax_upper

/-- The first-order linearization defect of the convex smooth summand is nonnegative
for every comparison point in its effective domain and base point in the interior. -/
lemma convexLinearizationDefect_nonneg
    {xPoint : E} (hxPoint : xPoint ∈ effective_domain f)
    (y : interior (effective_domain f)) :
    (0 : EReal) ≤ ℓ[f, xPoint, y] := by
  have hconv : ConvexOn ℝ (effective_domain f) (fun z ↦ (f z).toReal) :=
    convexOn_toReal_of_is_convex_function hproblem.f_convex (fun z _ ↦ hproblem.f_ne_bot z)
  have hyDiff :=
    (is_differentiable_at_of_mem_interior_effective_domain hproblem.f_ne_bot
      hproblem.f_toReal_smooth_on_interior_effective_domain y.2).2
  have hsupport :=
    hconv.firstOrder_of_hasFDerivAt hyDiff.hasFDerivAt (interior_subset y.2) hxPoint
  rw [HasGradientAt.fderiv_apply hyDiff.hasGradientAt] at hsupport
  have hreal :
      0 ≤
        (f xPoint).toReal - (f (y : E)).toReal -
          inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (xPoint - (y : E)) := by
    linarith
  have hfx_val :
      f xPoint = ((((f xPoint).toReal : ℝ)) : EReal) := by
    exact (EReal.coe_toReal (mem_effective_domain.mp hxPoint).ne (hproblem.f_ne_bot xPoint)).symm
  have hfy_val :
      f (y : E) = ((((f (y : E)).toReal : ℝ)) : EReal) := by
    exact
      (EReal.coe_toReal (mem_effective_domain.mp (interior_subset y.2)).ne
        (hproblem.f_ne_bot (y : E))).symm
  -- Rewrite the defect once and then read the supporting-hyperplane inequality on the real layer.
  rw [prox_gradient_linearization_defect_eq, hfx_val, hfy_val]
  simpa [EReal.coe_sub] using (EReal.coe_le_coe_iff.mpr hreal)

end

section

open scoped Gradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f : E → ℝ} {g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
variable [hproblem : IsFastProximalGradientProblem f g XStar FOpt Lf]
variable {y : ℕ → E} {L : ℕ → PosReal} {α : ℝ}

omit hproblem in
/-- Convexity of the real-valued smooth term makes the local
linearization defect of `f.toEReal` nonnegative at every base point. -/
lemma mfistaConvexLinearizationDefect_nonneg
    (hfast : IsFastProximalGradientProblem f g XStar FOpt Lf)
    {xPoint : E} (yI : interior (effective_domain f.toEReal)) :
    (0 : EReal) ≤ ℓ[f.toEReal, xPoint, yI] := by
  have hyDiff : DifferentiableAt ℝ f (yI : E) := hfast.f_smooth.1 _ (by simp)
  have hsupport :=
    hfast.toIsConvexCompositeSmoothMinimizationProblem.f_toReal_firstOrder
      (xBase := (yI : E)) (y := xPoint)
      (by simp [effective_domain, Function.toEReal])
      (by simpa only [Function.toEReal_apply, EReal.toReal_coe] using hyDiff)
      (by simp [effective_domain, Function.toEReal])
  have hreal :
      0 ≤ f xPoint - f (yI : E) - inner ℝ (∇ f (yI : E)) (xPoint - (yI : E)) := by
    simp only [Function.toEReal_apply, EReal.toReal_coe] at hsupport
    linarith
  rw [prox_gradient_linearization_defect_eq]
  simpa [Function.toEReal] using (EReal.coe_le_coe_iff.mpr hreal)

/-- After dropping the nonnegative convex linearization defect, the
fundamental prox-gradient inequality becomes a real inequality on finite endpoints. -/
lemma mfistaAcceptedProxGapReal
    {xPoint yPoint : E} {Lbar : PosReal}
    (hxPoint : xPoint ∈ effective_domain g)
    (haccepts :
      let xPlus := hproblem.proxPoint Lbar yPoint
      f xPlus ≤
        f yPoint +
          inner ℝ (∇ f yPoint) (xPlus - yPoint) +
          ((Lbar : ℝ) / 2) * ‖xPlus - yPoint‖ ^ (2 : ℕ)) :
    let yI := interior_effective_domain_point_of_real f yPoint
    let xPlus : E := hproblem.proxPoint Lbar yI
    ((Lbar : ℝ) / 2) * ‖xPoint - xPlus‖ ^ (2 : ℕ) -
        ((Lbar : ℝ) / 2) * ‖xPoint - yPoint‖ ^ (2 : ℕ) ≤
      ((f.toEReal + g) xPoint).toReal -
        ((f.toEReal + g) xPlus).toReal := by
  let yI := interior_effective_domain_point_of_real f yPoint
  let xPlus : E := hproblem.proxPoint Lbar yI
  have hxPlus :
      xPlus ∈ effective_domain g := by
    -- The prox-gradient step at the real base point always lands in `effective_domain g`.
    simpa [xPlus, yI, IsFastProximalGradientProblem.proxPoint] using!
      (@prox_grad_operator_mem_effective_domain_g E _ _ _ f.toEReal g
        hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ Lbar yI)
  have haccepts' :
      @proximal_gradient_backtracking_B2_accepts E _ _ _ f.toEReal g
        hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ Lbar yI := by
    -- Repackage the displayed upper model as the canonical B2 acceptance predicate.
    simpa [yI, IsFastProximalGradientProblem.proxPoint] using
      (@proximal_gradient_backtracking_B2_accepts_iff_fista_upper_model E _ _ _ f g
        hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ Lbar yPoint).2 haccepts
  have hfund :
      (((((Lbar : ℝ) / 2) * ‖xPoint - xPlus‖ ^ (2 : ℕ) -
          ((Lbar : ℝ) / 2) * ‖xPoint - yPoint‖ ^ (2 : ℕ) : ℝ)) : EReal) +
        ℓ[f.toEReal, xPoint, yI] ≤
        (f.toEReal + g) xPoint -
          (f.toEReal + g) xPlus := by
    -- Specialize the fundamental prox-gradient inequality at `xPoint` and the accepted point.
    simpa [xPlus, yI, IsFastProximalGradientProblem.proxPoint] using!
      (@fundamental_prox_grad_inequality E _ _ _ f.toEReal g
        hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ xPoint yI Lbar haccepts')
  have hdefect_nonneg :
      (0 : EReal) ≤ ℓ[f.toEReal, xPoint, yI] := by
    -- Convexity lets us drop the linearization defect from the accepted-step estimate.
    simpa [yI] using
      (mfistaConvexLinearizationDefect_nonneg
        (hfast := hproblem) (xPoint := xPoint) (yI := yI))
  have hstepE :
      (((((Lbar : ℝ) / 2) * ‖xPoint - xPlus‖ ^ (2 : ℕ) -
          ((Lbar : ℝ) / 2) * ‖xPoint - yPoint‖ ^ (2 : ℕ) : ℝ)) : EReal) ≤
        (f.toEReal + g) xPoint -
          (f.toEReal + g) xPlus := by
    have hbase :
        (((((Lbar : ℝ) / 2) * ‖xPoint - xPlus‖ ^ (2 : ℕ) -
            ((Lbar : ℝ) / 2) * ‖xPoint - yPoint‖ ^ (2 : ℕ) : ℝ)) : EReal) ≤
          (((((Lbar : ℝ) / 2) * ‖xPoint - xPlus‖ ^ (2 : ℕ) -
              ((Lbar : ℝ) / 2) * ‖xPoint - yPoint‖ ^ (2 : ℕ) : ℝ)) : EReal) +
            ℓ[f.toEReal, xPoint, yI] := by
      exact le_add_of_nonneg_right hdefect_nonneg
    exact le_trans hbase hfund
  change _ ≤ ((f.toEReal + g) xPoint).toReal - ((f.toEReal + g) xPlus).toReal
  have hxPoint_val := IsConvexCompositeSmoothMinimizationProblem.add_apply_eq_coe_toReal_add_of_mem_effective_domain_g
    (hproblem := hproblem.toIsConvexCompositeSmoothMinimizationProblem) hxPoint
  have hxPlus_val := IsConvexCompositeSmoothMinimizationProblem.add_apply_eq_coe_toReal_add_of_mem_effective_domain_g
    (hproblem := hproblem.toIsConvexCompositeSmoothMinimizationProblem) hxPlus
  rw [hxPoint_val, hxPlus_val, ← EReal.coe_sub] at hstepE
  rw [hxPoint_val, hxPlus_val, EReal.toReal_coe, EReal.toReal_coe]
  exact EReal.coe_le_coe_iff.mp hstepE

/-- The accepted stepsize rule supplies both monotonicity of
`L_n` and the uniform cap `L_n ≤ α L_f`. -/
lemma mfistaStepsizeControl
    (hrule : hproblem.SublinearRateStepsizeRule y L α) :
    (∀ n, (L n : ℝ) ≤ (L (n + 1) : ℝ)) ∧
      (∀ n, (L n : ℝ) ≤ α * (Lf : ℝ)) :=
  by
  constructor
  · intro n
    rcases hrule with ⟨_, hLf_rule⟩ | ⟨_, _, _, _, hB3⟩
    · -- In the constant branch, all stepsizes are exactly `L_f`.
      rw [hLf_rule n, hLf_rule (n + 1)]
    · -- In the B3 branch, each accepted stepsize is at least the previous accepted stepsize.
      simpa [proximal_gradient_backtracking_B2_previous_stepsize_succ] using
        (backtracking_B3_local_stepsize_bounds
          (f := f) (g := g) (Lf := Lf)
          (hg_proper := hproblem.g_proper) (hg_closed := ⟨hproblem.g_closed⟩)
          (hg_convex := ⟨hproblem.g_convex⟩)
          hproblem.f_smooth hB3 (n + 1)).1
  · intro n
    rcases hrule with ⟨hα, hLf_rule⟩ | ⟨hLf_pos, s, η, hα, hB3⟩
    · -- In the constant branch, the stepsize rule is literally `L_n = L_f` and `α = 1`.
      rw [hα, hLf_rule n]
      simpa using (le_rfl : (Lf : ℝ) ≤ (Lf : ℝ))
    · -- In the B3 branch, combine the B3 upper bound with the identity
      -- `α L_f = max {η L_f, s}`.
      rcases hproblem.uses_backtracking_procedure_B3_rule_stepsize_bounds s η hB3 n with
        ⟨_, hLn_upper⟩
      calc
        (L n : ℝ) ≤ max ((η : ℝ) * (Lf : ℝ)) (s : ℝ) := hLn_upper
        _ = α * (Lf : ℝ) := by
          symm
          rw [hα, max_mul_of_nonneg _ _ hLf_pos.le, div_mul_cancel₀ _ hLf_pos.ne']

end

namespace IsCompositeSmoothMinimizationProblem

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
variable {x : ℕ → E} {L : ℕ → PosReal}

/-- Every successor of a proximal-gradient trajectory for a smooth composite problem has
finite objective value, equal to the cast of its real value. -/
lemma nextObjective_eq_coe_toReal
    (hproblem : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf)
    (htraj : is_proximal_gradient_trajectory f g x L)
    (k : ℕ) :
    (f + g) (x (k + 1)) = (((((f + g) (x (k + 1))).toReal : ℝ)) : EReal) := by
  have hxsucc : x (k + 1) ∈ effective_domain g :=
    @proximal_gradient_positive_iterate_mem_effective_domain_g E _ _ _ f g Lf
      hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩
      hproblem.f_ne_bot hproblem.f_effective_domain_convex
      hproblem.g_effective_domain_subset_interior_f_effective_domain
      hproblem.f_toReal_smooth_on_interior_effective_domain x L htraj k
  have hobj :=
    @proximal_gradient_objective_eq_real_of_mem_effective_domain_g E _ _ _ f g
      hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩
      hproblem.f_ne_bot hproblem.g_effective_domain_subset_interior_f_effective_domain (x (k + 1)) hxsucc
  rw [hobj, EReal.toReal_coe]

/-- At a point in the effective domain of `g` in a smooth composite problem, the cast of
the real objective gap equals the extended-real objective minus the recorded optimal value. -/
lemma objectiveGap_eq_coe_sub_toReal
    (hproblem : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf)
    {z : E} (hz : z ∈ effective_domain g) :
    (((((f + g) z).toReal - FOpt : ℝ)) : EReal) = (f + g) z - (FOpt : EReal) := by
  exact @ProximalGradient.optimality_gap_eq_coe_sub_toReal E _ _ _ f g
    hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ FOpt
    hproblem.f_ne_bot hproblem.g_effective_domain_subset_interior_f_effective_domain z hz

/-- At every successor of a proximal-gradient trajectory for a smooth composite problem,
the cast of the real objective gap equals the extended-real objective gap. -/
lemma nextGap_eq_coe_sub_toReal
    (hproblem : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf)
    (htraj : is_proximal_gradient_trajectory f g x L)
    (k : ℕ) :
    (((((f + g) (x (k + 1))).toReal - FOpt : ℝ)) : EReal) =
      (f + g) (x (k + 1)) - (FOpt : EReal) := by
  have hxsucc : x (k + 1) ∈ effective_domain g :=
    @proximal_gradient_positive_iterate_mem_effective_domain_g E _ _ _ f g Lf
      hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩
      hproblem.f_ne_bot hproblem.f_effective_domain_convex
      hproblem.g_effective_domain_subset_interior_f_effective_domain
      hproblem.f_toReal_smooth_on_interior_effective_domain x L htraj k
  exact hproblem.objectiveGap_eq_coe_sub_toReal hxsucc

/-- The real objective gap at every successor of a proximal-gradient trajectory for a
smooth composite problem is nonnegative. -/
lemma nextGap_nonneg
    (hproblem : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf)
    (htraj : is_proximal_gradient_trajectory f g x L)
    (k : ℕ) :
    0 ≤ ((f + g) (x (k + 1))).toReal - FOpt := by
  have hxsucc : x (k + 1) ∈ effective_domain g :=
    @proximal_gradient_positive_iterate_mem_effective_domain_g E _ _ _ f g Lf
      hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩
      hproblem.f_ne_bot hproblem.f_effective_domain_convex
      hproblem.g_effective_domain_subset_interior_f_effective_domain
      hproblem.f_toReal_smooth_on_interior_effective_domain x L htraj k
  exact sub_nonneg.mpr <|
    @proximal_gradient_toReal_ge_FOpt_of_isGLB E _ _ _ f g
      hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ FOpt hproblem.optimal_value_isGLB
      hproblem.f_ne_bot hproblem.g_effective_domain_subset_interior_f_effective_domain (x (k + 1)) hxsucc

end IsCompositeSmoothMinimizationProblem

module

public import ReasLib.Optimization.Problems.CompositeProblem
public import ReasLib.Optimization.Algorithms.ProximalGradient.Iteration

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

/-- Every point in the optimal set of a fast proximal-gradient problem attains the
composite objective value. -/
lemma vfista_objective_eq_optimal_value_of_mem_optimal_set
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : PosReal}
    (hfast : IsFastProximalGradientProblem f g XStar FOpt (PosReal.toNNReal Lf))
    {x : E} (hx : x ∈ XStar) :
    (f.toEReal + g) x = (FOpt : EReal) :=
  hfast.toIsConvexCompositeSmoothMinimizationProblem.objective_eq_optimalValue_of_mem_optimalSet hx

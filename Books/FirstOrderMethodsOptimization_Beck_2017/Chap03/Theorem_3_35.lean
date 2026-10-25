import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_17
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_12
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_13
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_15
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_30
import ReasLib.Analysis.Convex.ProperFunction
import ReasLib.Analysis.Convex.Subdifferential.Gradient
import ReasLib.Optimization.Optimality.StationaryPoint

open InnerProductSpace (toDual)
open scoped Topology Gradient

universe u

/- Theorem 3.35: Local minimality of a differentiable-plus-convex composite forces the gradient functional to dominate the decrease of the convex summand toward any point in its effective domain. -/
#check (_root_.compositeDirectionalLowerBound_of_isLocalMin :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f g : E → EReal} {xStar : E}
    (hgproper : IsProperExtendedRealFunction g)
    (hgconvex : is_convex_function g)
    (hdom : effective_domain g ⊆ interior (finite_domain f))
    (hxStar : xStar ∈ effective_domain g)
    (hdiff : is_differentiable_at f xStar)
    (hlocal : IsLocalMin (fun x ↦ f x + g x) xStar)
    {y : E} (hy : y ∈ effective_domain g),
    (g xStar).toReal - (g y).toReal ≤
      toDual ℝ E (∇ (fun z ↦ (f z).toReal) xStar) (y - xStar))

/- Theorem 3.35: The gradient functional of a convex extended-real-valued function belongs to its algebraic subdifferential at every point where the function is differentiable. -/
#check (_root_.toDualGradient_mem_subdifferential_of_convex_differentiableAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → EReal} {xStar : E}
    (hfconvex : is_convex_function f)
    (hdiff : is_differentiable_at f xStar),
    (toDual ℝ E (∇ (fun y ↦ (f y).toReal) xStar) : Module.Dual ℝ E) ∈
      subdifferential f xStar)

/- Theorem 3.35: Composite stationarity with a convex smooth summand gives a zero algebraic subgradient of the sum. -/
#check (_root_.zero_mem_subdifferential_composite_of_isStationaryPoint :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f g : E → EReal} {xStar : E}
    (hfconvex : is_convex_function f)
    (hstat : is_stationary_point f g xStar),
    (0 : Module.Dual ℝ E) ∈ subdifferential (fun x ↦ f x + g x) xStar)

/- Theorem 3.35: The sum of a proper extended-real-valued function and another function is infinite outside the effective domain of the latter. -/
#check (_root_.compositeObjective_eq_top_of_not_memEffectiveDomain :
  ∀ {E : Type u} {f g : E → EReal}
    (hfproper : IsProperExtendedRealFunction f)
    {y : E} (hy : y ∉ effective_domain g),
    (fun x ↦ f x + g x) y = ⊤)

/- Theorem 3.35: A feasible local minimizer of a proper smooth-plus-convex composite is stationary when the effective domain of the convex summand lies in the interior finite domain of the smooth term. -/
#check (_root_.is_stationary_point_of_isLocalMin :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f g : E → EReal} {xStar : E}
    (hfproper : IsProperExtendedRealFunction f)
    (hgproper : IsProperExtendedRealFunction g)
    (hgconvex : is_convex_function g)
    (hdom : effective_domain g ⊆ interior (finite_domain f))
    (hxStar : xStar ∈ effective_domain g)
    (hdiff : is_differentiable_at f xStar)
    (hlocal : IsLocalMin (fun x ↦ f x + g x) xStar),
    is_stationary_point f g xStar)

/- Theorem 3.35: For a proper convex composite satisfying the interior-domain qualification, a feasible differentiability point is a global minimizer on the whole space exactly when it is stationary. -/
#check (_root_.isMinOn_univ_iff_is_stationary_point :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f g : E → EReal} {xStar : E}
    (hfproper : IsProperExtendedRealFunction f)
    (hgproper : IsProperExtendedRealFunction g)
    (hgconvex : is_convex_function g)
    (hdom : effective_domain g ⊆ interior (finite_domain f))
    (hxStar : xStar ∈ effective_domain g)
    (hdiff : is_differentiable_at f xStar)
    (hfconvex : is_convex_function f),
    IsMinOn (fun x ↦ f x + g x) Set.univ xStar ↔
      is_stationary_point f g xStar)

/- Theorem 3.35: stationarity and minimization on the effective domain. -/
#check (_root_.isMinOn_iff_is_stationary_point :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f g : E → EReal} {xStar : E}
    (hfproper : IsProperExtendedRealFunction f)
    (hgproper : IsProperExtendedRealFunction g)
    (hgconvex : is_convex_function g)
    (hdom : effective_domain g ⊆ interior (finite_domain f))
    (hxStar : xStar ∈ effective_domain g)
    (hdiff : is_differentiable_at f xStar)
    (hfconvex : is_convex_function f),
    IsMinOn (fun x ↦ f x + g x) (effective_domain g) xStar ↔
      is_stationary_point f g xStar)



/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
-/

module

public import ReasLib.Analysis.Convex.SubgradientNormBound
public import ReasLib.Analysis.Calculus.LSmooth
public import ReasLib.Order.Minimizer
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Order.Filter.Extr
public import ReasLib.Analysis.Convex.Subdifferential.Bounded

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The core composite-convex minimization assumptions for `min_x (f x + g x)`: `f` and `g` are
proper, closed, and convex, `dom(g) ⊆ interior(dom(f))`, and `XStar = X^*` is the nonempty
optimal set with optimal value `FOpt = F_opt`. -/
class IsCompositeConvexMinimizationProblem
    (f g : E → EReal) (XStar : Set E) (FOpt : ℝ)
    : Prop extends IsProperExtendedRealFunction f where
  g_proper : IsProperExtendedRealFunction g
  f_closed : LowerSemicontinuous f
  f_convex : is_convex_function f
  g_closed : LowerSemicontinuous g
  g_convex : is_convex_function g
  g_effective_domain_subset_interior_f_effective_domain :
    effective_domain g ⊆ interior (effective_domain f)
  optimal_set_eq : XStar = {x | IsMinOn (fun y ↦ f y + g y) Set.univ x}
  optimal_set_nonempty : XStar.Nonempty
  optimal_value_isGLB : IsGLB (Set.range (fun x ↦ f x + g x)) (FOpt : EReal)

/-- The composite mirror-descent assumptions for `min_x {F(x) = f(x) + g(x)}` consist of
the core composite-convex assumptions together with the
bounded-subgradient clause that every continuous-dual subgradient of `f` at every point of
`dom(g)` has norm at most `L_f > 0`. -/
class IsCompositeMirrorDescentProblem
    (f g : E → EReal) (XStar : Set E) (FOpt Lf : ℝ)
    : Prop extends IsCompositeConvexMinimizationProblem f g XStar FOpt where
  Lf_pos : 0 < Lf
  subgradient_norm_le {x : E} {s : StrongDual ℝ E}
      (hx : x ∈ effective_domain g) (hs : s ∈ strongDualSubdifferential f x) :
      ‖s‖ ≤ Lf

/-- A composite convex minimization problem packages both existence of minimizers and the
greatest-lower-bound characterization of the optimal value. -/
instance instFactCompositeOptimalSetNonemptyAndOptimalValueIsGLB
    {f g : E → EReal} {XStar : Set E} {FOpt : ℝ}
    [h : IsCompositeConvexMinimizationProblem f g XStar FOpt] :
    Fact (XStar.Nonempty ∧ IsGLB (Set.range (fun x ↦ f x + g x)) (FOpt : EReal)) where
  out := ⟨h.optimal_set_nonempty, h.optimal_value_isGLB⟩

/-- A composite mirror-descent problem induces a uniform subgradient norm bound on
`effective_domain g` with bound constant `Lf`. -/
def IsCompositeMirrorDescentProblem.subgradientNormBoundOn
    {f g : E → EReal} {XStar : Set E} {FOpt Lf : ℝ}
    (h : IsCompositeMirrorDescentProblem f g XStar FOpt Lf) :
    SubgradientNormBoundOn f (effective_domain g) :=
  { L_f := Lf
    L_f_pos := h.Lf_pos
    norm_le := h.subgradient_norm_le }

/-- A composite mirror-descent problem canonically packages nonemptiness of the optimal set, the
greatest-lower-bound characterization of the optimal value, and positivity of `L_f`. -/
instance instFactCompositeOptimalSetNonemptyOptimalValueIsGLBAndLfPos
    {f g : E → EReal} {XStar : Set E} {FOpt Lf : ℝ}
    [h : IsCompositeMirrorDescentProblem f g XStar FOpt Lf] :
    Fact (XStar.Nonempty ∧ IsGLB (Set.range (fun x ↦ f x + g x)) (FOpt : EReal) ∧ 0 < Lf) where
  out := ⟨h.optimal_set_nonempty, h.optimal_value_isGLB, h.Lf_pos⟩

/-- The smooth composite minimization assumptions for the pointwise objective `f + g`:
`g` is proper, lower semicontinuous, and convex; `f` never takes the value `-∞`, is lower
semicontinuous, has convex effective domain, and its real restriction is `Lf`-smooth on the
interior of that domain. The effective domain of `g` lies in this interior, `XStar` is the
nonempty set of global minimizers, and `FOpt` is the greatest lower bound of the objective
range. -/
class IsCompositeSmoothMinimizationProblem
    (f g : E → EReal) (XStar : outParam (Set E)) (FOpt : outParam ℝ) (Lf : NNReal) : Prop where
  f_ne_bot : ∀ x, f x ≠ ⊥
  g_proper : IsProperExtendedRealFunction g
  f_closed : LowerSemicontinuous f
  g_closed : LowerSemicontinuous g
  g_convex : is_convex_function g
  f_effective_domain_convex : Convex ℝ (effective_domain f)
  g_effective_domain_subset_interior_f_effective_domain :
    effective_domain g ⊆ interior (effective_domain f)
  f_toReal_smooth_on_interior_effective_domain :
    is_l_smooth_on (fun x ↦ (f x).toReal) (interior (effective_domain f)) Lf
  optimal_set_eq :
    XStar = unconstrained_problem_solutions (f + g)
  optimal_set_nonempty : XStar.Nonempty
  optimal_value_isGLB :
    IsGLB (Set.range (f + g)) (FOpt : EReal)

namespace IsCompositeSmoothMinimizationProblem

variable {f g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}

/-- The compatibility hypothesis `effective_domain g ⊆ interior (effective_domain f)` and
properness of `g` force `effective_domain f` to be nonempty. -/
theorem f_effective_domain_nonempty
    (h : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf) :
    (effective_domain f).Nonempty := by
  rcases h.g_proper.effective_domain_nonempty with ⟨x, hx⟩
  refine ⟨x, interior_subset (h.g_effective_domain_subset_interior_f_effective_domain hx)⟩

/-- A composite smooth minimization problem canonically provides properness of the smooth term
`f`. -/
theorem f_proper
    (h : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf) :
    IsProperExtendedRealFunction f where
  ne_bot := h.f_ne_bot
  effective_domain_nonempty := h.f_effective_domain_nonempty

/-- The smooth term of a composite smooth minimization problem is proper. -/
instance instIsProperExtendedRealFunctionOfIsCompositeSmoothMinimizationProblem
    (h : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf) :
    IsProperExtendedRealFunction f :=
  h.f_proper

/-- The nonsmooth term of a composite smooth minimization problem is proper. -/
instance instIsProperExtendedRealFunctionRight
    (h : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf) :
    IsProperExtendedRealFunction g :=
  h.g_proper

/-- The nonsmooth term of a composite smooth minimization problem yields a `Fact` witness for
lower semicontinuity. -/
instance instFactLowerSemicontinuousRightOfIsCompositeSmoothMinimizationProblem
    (h : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf) :
    Fact (LowerSemicontinuous g) :=
  ⟨h.g_closed⟩

/-- The nonsmooth term of a composite smooth minimization problem yields a `Fact` witness for
convexity. -/
instance instFactIsConvexFunctionRightOfIsCompositeSmoothMinimizationProblem
    (h : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf) :
    Fact (is_convex_function g) :=
  ⟨h.g_convex⟩

end IsCompositeSmoothMinimizationProblem

end

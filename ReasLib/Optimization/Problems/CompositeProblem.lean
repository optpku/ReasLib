/-
Project repository: https://github.com/optpku/ReasLib
-/


/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
-/

module

public import ReasLib.Analysis.Convex.SubgradientNormBound
public import ReasLib.Analysis.Convex.ConstrainedFunction
public import ReasLib.Optimization.Problems.ConstrainedProblem
public import ReasLib.Analysis.Calculus.LSmooth
public import ReasLib.Order.Minimizer
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Order.Filter.Extr
public import ReasLib.Analysis.Convex.SubdifferentialBounded
public import ReasLib.Lean.PrivateAccess

/-!
# Composite minimization problems

The objective is the pointwise sum of two extended-real functions. The
convex and mirror-descent models package a nonempty optimal set and its
optimal value, with the mirror-descent model also bounding subgradients of
the first term on the domain of the second. The smooth model requires a
Lipschitz gradient on the domain of the nonsmooth term and includes a
conversion from constrained convex minimization using the feasible-set
indicator.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapters 9 and 10.
-/

@[expose] public section

universe u v

/-- The composite objective formed by adding two functions pointwise. -/
abbrev CompositeMinimization.objective {E : Type u} {α : Type v} [Add α]
    (f g : E → α) : E → α := f + g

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
theorem instIsProperExtendedRealFunctionOfIsCompositeSmoothMinimizationProblem
    (h : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf) :
    IsProperExtendedRealFunction f :=
  h.f_proper

/-- The nonsmooth term of a composite smooth minimization problem is proper. -/
theorem instIsProperExtendedRealFunctionRight
    (h : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf) :
    IsProperExtendedRealFunction g :=
  h.g_proper

/-- The nonsmooth term of a composite smooth minimization problem yields a `Fact` witness for
lower semicontinuity. -/
theorem instFactLowerSemicontinuousRightOfIsCompositeSmoothMinimizationProblem
    (h : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf) :
    Fact (LowerSemicontinuous g) :=
  ⟨h.g_closed⟩

/-- The nonsmooth term of a composite smooth minimization problem yields a `Fact` witness for
convexity. -/
theorem instFactIsConvexFunctionRightOfIsCompositeSmoothMinimizationProblem
    (h : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf) :
    Fact (is_convex_function g) :=
  ⟨h.g_convex⟩

/-- Every minimizer in `XStar` of a smooth composite minimization problem attains the
recorded finite optimal value `FOpt` of `f + g`. -/
lemma objective_eq_optimalValue_of_mem_optimalSet
    (h : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf)
    {x : E} (hx : x ∈ XStar) :
    (f + g) x = (FOpt : EReal) := by
  -- The optimizer-set field identifies `x` as a global minimizer of the composite objective.
  apply le_antisymm
  · exact h.optimal_value_isGLB.2 <| by
      rintro _ ⟨y, rfl⟩
      have hx_opt : x ∈ unconstrained_problem_solutions (f + g) := by
        simpa [h.optimal_set_eq] using hx
      exact (mem_unconstrained_problem_solutions_iff_forall_le.mp hx_opt) y
  · exact h.optimal_value_isGLB.1 ⟨x, rfl⟩

end IsCompositeSmoothMinimizationProblem


variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A constrained convex minimization problem whose real objective is smooth on the interior
of its effective domain induces a composite smooth problem with penalty `extendedIndicator C`. -/
theorem IsConstrainedConvexProblem.toIsCompositeSmoothMinimizationProblem
    {f : E → EReal} {C XStar : Set E} {fOpt : ℝ} {Lf : NNReal}
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (h_smooth : is_l_smooth_on (fun x ↦ (f x).toReal) (interior (effective_domain f)) Lf) :
    IsCompositeSmoothMinimizationProblem f (extendedIndicator C) XStar fOpt Lf := by
  have h_ne_bot_off : ∀ y ∉ C, f y ≠ ⊥ := fun y _ ↦ h_problem.ne_bot y
  have hC_dom : (C ∩ effective_domain f).Nonempty := by
    rcases h_problem.feasible_nonempty with ⟨x, hxC⟩
    exact ⟨x, hxC, interior_subset (h_problem.feasible_subset_interior_effective_domain hxC)⟩
  have h_indicator_proper : IsProperExtendedRealFunction (extendedIndicator C) := by
    refine
      { ne_bot := ?_
        effective_domain_nonempty := ?_ }
    · intro x
      by_cases hx : x ∈ C <;> simp [extendedIndicator, hx]
    · rcases h_problem.feasible_nonempty with ⟨x, hxC⟩
      exact ⟨x, by simpa using hxC⟩
  have h_zero_convex : is_convex_function (0 : E → EReal) := by
    refine (is_convex_function_iff_convexOn_toReal ?_).2 ?_
    · intro x hx
      simp
    · simpa [effective_domain] using
        (convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set E)))
  have h_indicator_convex : is_convex_function (extendedIndicator C) := by
    have h_constrained_convex :
        is_convex_function (constrained_problem_objective (0 : E → EReal) C) :=
      is_convex_function_constrained_problem_objective h_zero_convex h_problem.feasible_convex
    rw [constrained_problem_objective_eq_add_extendedIndicator
      (0 : E → EReal) C (fun _ _ ↦ by simp)] at h_constrained_convex
    simpa using h_constrained_convex
  refine
    { f_ne_bot := h_problem.ne_bot
      g_proper := h_indicator_proper
      f_closed := h_problem.closed
      g_closed :=
        (extendedIndicator_lowerSemicontinuous_iff_isClosed C).2 h_problem.feasible_closed
      g_convex := h_indicator_convex
      f_effective_domain_convex :=
        effective_domain_convex_of_is_convex_function h_problem.convex
      g_effective_domain_subset_interior_f_effective_domain := by
        simpa using h_problem.feasible_subset_interior_effective_domain
      f_toReal_smooth_on_interior_effective_domain := h_smooth
      optimal_set_eq := by
        calc
          XStar = constrained_problem_solutions f C := h_problem.optimal_set_eq
          _ = unconstrained_problem_solutions
              ((f + extendedIndicator C)) := by
            symm
            exact
              unconstrained_solutions_add_extendedIndicator_eq
                f C hC_dom h_ne_bot_off
      optimal_set_nonempty := h_problem.optimal_set_nonempty
      optimal_value_isGLB := by
        refine ⟨?_, ?_⟩
        · rintro _ ⟨x, rfl⟩
          by_cases hxC : x ∈ C
          · simpa [extendedIndicator, hxC] using
              h_problem.optimal_value_isGLB.left ⟨x, hxC, rfl⟩
          · have hx_top :
                (f + extendedIndicator C) x = ⊤ := by
              simpa [Pi.add_apply, extendedIndicator, hxC] using
                EReal.add_top_of_ne_bot (h_ne_bot_off x hxC)
            simp [hx_top]
        · intro b hb
          exact h_problem.optimal_value_isGLB.right <| by
            rintro _ ⟨x, hxC, rfl⟩
            exact hb ⟨x, by simp [extendedIndicator, hxC]⟩ }


end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f g : E → EReal} {XStar : Set E} {FOpt : ℝ}

/-- Every optimal point of a composite convex minimization problem lies in the effective domain
of its penalty `g`. -/
lemma mirrorCOptimalPoint_memEffectiveDomain
    (h_problem : IsCompositeConvexMinimizationProblem f g XStar FOpt)
    {xStar : E} (hxStar : xStar ∈ XStar) :
    xStar ∈ effective_domain g := by
  -- Compare the optimal point against a finite point of `g` to rule out `g xStar = ⊤`.
  have hxStar_min : IsMinOn (fun y ↦ f y + g y) Set.univ xStar := by
    simpa [h_problem.optimal_set_eq] using hxStar
  obtain ⟨z, hz_dom⟩ := h_problem.g_proper.effective_domain_nonempty
  have hz_f : z ∈ effective_domain f := by
    exact interior_subset
      (h_problem.g_effective_domain_subset_interior_f_effective_domain hz_dom)
  have hz_sum_lt_top : f z + g z < ⊤ := by
    exact EReal.add_lt_top (mem_effective_domain.mp hz_f).ne (mem_effective_domain.mp hz_dom).ne
  have hxStar_le_z : f xStar + g xStar ≤ f z + g z := by
    exact (isMinOn_iff.mp hxStar_min) z (by simp)
  have hxStar_sum_lt_top : f xStar + g xStar < ⊤ := by
    exact lt_of_le_of_lt hxStar_le_z hz_sum_lt_top
  have hg_ne_top : g xStar ≠ ⊤ := by
    intro hg_top
    have hf_ne_bot : f xStar ≠ ⊥ := h_problem.toIsProperExtendedRealFunction.ne_bot xStar
    have hsum_top : f xStar + g xStar = ⊤ := by
      simp [hg_top, hf_ne_bot]
    exact (ne_of_lt hxStar_sum_lt_top) hsum_top
  exact mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hg_ne_top)

/-- At every optimal point of a composite convex minimization problem, the real part of the
composite objective equals the recorded optimal value. -/
lemma compositeOptimalPoint_toReal_eq_FOpt
    (h_problem : IsCompositeConvexMinimizationProblem f g XStar FOpt)
    {xStar : E} (hxStar : xStar ∈ XStar) :
    (f xStar + g xStar).toReal = FOpt := by
  -- The optimizer-induced GLB agrees with the stored optimal value.
  have hxStar_min : IsMinOn (fun y ↦ f y + g y) Set.univ xStar := by
    simpa [h_problem.optimal_set_eq] using hxStar
  have hvalue :
      f xStar + g xStar = (FOpt : EReal) := by
    exact IsGLB.unique
      (by simpa [Set.mem_range] using! hxStar_min.isGLB (by simp))
      h_problem.optimal_value_isGLB
  rw [hvalue]
  exact EReal.toReal_coe FOpt

end

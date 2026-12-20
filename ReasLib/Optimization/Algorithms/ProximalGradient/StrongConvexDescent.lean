/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.ConvexCompositeSmooth
public import ReasLib.Optimization.Algorithms.ProximalGradient.ERealDescent
public import ReasLib.Analysis.Convex.StrongConvex

/-!
# One-step descent for strongly convex proximal gradient

Strong convexity bounds the first-order linearization error from below by
`σ / 2` times the squared displacement. Combining this bound with the accepted
upper model gives a comparison inequality for one proximal-gradient step.

At an optimizer, the successor objective gap is bounded by the difference of
weighted squared distances before and after the step, with weights
`(L - σ) / 2` and `L / 2`, respectively. The module gives real and extended-real
versions for fixed curvature and for trajectories using the B2 backtracking test.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

public section

noncomputable section

universe u

open PosReal
open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

variable {f : E → ℝ} {g : E → EReal} {XStar : Set E} {FOpt : ℝ}
variable {Lf σ : PosReal}
variable {x0 xStar : E}

/-- Global smoothness of the real term with modulus `Lf` implies acceptance of the fixed curvature
`Lf` in the B2 upper-model test at every real base point. -/
lemma smooth_upper_model_accepts_at_real_point
    [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (hfast : IsFastProximalGradientProblem f g XStar FOpt (toNNReal Lf))
    (y : E) :
    proximal_gradient_backtracking_B2_accepts
      f.toEReal g Lf
      (interior_effective_domain_point_of_real f y) := by
  let yBase := interior_effective_domain_point_of_real f y
  let xNext : E := T[Lf, f.toEReal, g] yBase
  have hdescent :
      f xNext ≤
        f y +
          inner ℝ (∇ f y) (xNext - y) +
          ((Lf : ℝ) / 2) * ‖xNext - y‖ ^ (2 : ℕ) := by
    -- The standing smoothness field provides the upper model at any real base point.
    simpa [xNext, yBase, PosReal.coe_toNNReal, norm_sub_rev] using
      (is_l_smooth_on_univ_descent_lemma hfast.f_smooth y xNext)
  -- Repackage the real-valued upper model as the B2 acceptance predicate.
  refine (proximal_gradient_backtracking_B2_accepts_iff f.toEReal g Lf yBase).2 ?_
  exact EReal.coe_le_coe_iff.mpr <| by
    simpa [xNext, yBase, Function.toEReal, add_assoc] using! hdescent

/-- For a globally smooth, strongly convex real term, the first-order linearization defect
is at least `σ ‖x - y‖² / 2`. -/
lemma strong_convexity_linearization_defect_lower_bound_real
    (hproblem : IsFastProximalGradientProblem f g XStar FOpt (toNNReal Lf))
    (hstrong : StrongConvexOn Set.univ (σ : ℝ) f)
    (x y : E) :
    ((σ : ℝ) / 2) * ‖x - y‖ ^ (2 : ℕ) ≤
      f x - f y - inner ℝ (∇ f y) (x - y) := by
  have hy : DifferentiableAt ℝ f y := hproblem.f_smooth.1 y (Set.mem_univ y)
  have h := hstrong.firstOrder_of_hasFDerivAt hy.hasFDerivAt (Set.mem_univ y) (Set.mem_univ x)
  rw [HasGradientAt.fderiv_apply hy.hasGradientAt] at h
  linarith

/-- For a globally smooth, strongly convex real term, the extended-real linearization defect
`ℓ_f(x, y)` is at least `σ ‖x - y‖² / 2`. -/
lemma strong_convexity_linearization_defect_lower_bound
    (hproblem : IsFastProximalGradientProblem f g XStar FOpt (toNNReal Lf))
    (hstrong : StrongConvexOn Set.univ (σ : ℝ) f)
    (x y : E) :
    ((((σ : ℝ) / 2) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
      ℓ[f.toEReal, x, interior_effective_domain_point_of_real f y] := by
  have hreal :
      ((σ : ℝ) / 2) * ‖x - y‖ ^ (2 : ℕ) ≤
        f x - f y - inner ℝ (∇ f y) (x - y) :=
    strong_convexity_linearization_defect_lower_bound_real hproblem hstrong x y
  -- Rewrite the defect once, then coerce the real inequality into `EReal`.
  rw [prox_gradient_linearization_defect_eq]
  simpa [Function.toEReal] using! (EReal.coe_le_coe_iff.mpr hreal)

/-- The objective decrease from a comparison point to a proximal-gradient update is bounded
below by the quadratic estimate with coefficients `Lf / 2` and `(Lf - σ) / 2`. -/
lemma vfista_prox_gap_strongly_convex
    (hproblem : IsFastProximalGradientProblem f g XStar FOpt (toNNReal Lf))
    [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (hstrong : StrongConvexOn Set.univ (σ : ℝ) f)
    (x y : E) :
    let yI := interior_effective_domain_point_of_real f y
    let xPlus := T[Lf, f.toEReal, g] yI
    (f.toEReal + g) x - (f.toEReal + g) xPlus ≥
      (((((Lf : ℝ) / 2) * ‖x - xPlus‖ ^ (2 : ℕ) -
          (((Lf : ℝ) - (σ : ℝ)) / 2) * ‖x - y‖ ^ (2 : ℕ) : ℝ)) : EReal) := by
  let yI := interior_effective_domain_point_of_real f y
  let xPlus : E := T[Lf, f.toEReal, g] yI
  have hfund :
      (f.toEReal + g) x - (f.toEReal + g) xPlus ≥
        (((((Lf : ℝ) / 2) * ‖x - xPlus‖ ^ (2 : ℕ) -
            ((Lf : ℝ) / 2) * ‖x - y‖ ^ (2 : ℕ) : ℝ)) : EReal) +
          ℓ[f.toEReal, x, yI] := by
    -- Specialize the fundamental prox-gradient inequality at the real base point `y`.
    simpa [yI, xPlus] using!
      (fundamental_prox_grad_inequality
        x yI Lf
        (smooth_upper_model_accepts_at_real_point hproblem y))
  have hlin :
      ((((σ : ℝ) / 2) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
        ℓ[f.toEReal, x, yI] := by
    -- Insert the strong-convexity lower bound for the linearization defect.
    simpa [yI] using
      (strong_convexity_linearization_defect_lower_bound hproblem hstrong x y)
  have hinsert :
      (((((Lf : ℝ) / 2) * ‖x - xPlus‖ ^ (2 : ℕ) -
          (((Lf : ℝ) - (σ : ℝ)) / 2) * ‖x - y‖ ^ (2 : ℕ) : ℝ)) : EReal) ≤
        (((((Lf : ℝ) / 2) * ‖x - xPlus‖ ^ (2 : ℕ) -
            ((Lf : ℝ) / 2) * ‖x - y‖ ^ (2 : ℕ) : ℝ)) : EReal) +
          ℓ[f.toEReal, x, yI] := by
    let q0 : ℝ :=
      ((Lf : ℝ) / 2) * ‖x - xPlus‖ ^ (2 : ℕ) -
        ((Lf : ℝ) / 2) * ‖x - y‖ ^ (2 : ℕ)
    have hadd :
        ((((σ : ℝ) / 2) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal) + (q0 : EReal) ≤
          ℓ[f.toEReal, x, yI] + (q0 : EReal) := by
      simpa [add_comm] using add_le_add_right hlin ((q0 : ℝ) : EReal)
    have hadd' :
        (q0 : EReal) + ((((σ : ℝ) / 2) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
          (q0 : EReal) + ℓ[f.toEReal, x, yI] := by
      simpa [add_comm, add_left_comm, add_assoc] using hadd
    -- Collapse the added quadratic term into the coefficient `(L_f - σ) / 2`.
    have hq :
        (((((Lf : ℝ) / 2) * ‖x - xPlus‖ ^ (2 : ℕ) -
            (((Lf : ℝ) - (σ : ℝ)) / 2) * ‖x - y‖ ^ (2 : ℕ) : ℝ)) : EReal) =
          (q0 : EReal) + ((((σ : ℝ) / 2) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal) := by
      rw [← EReal.coe_add]
      congr 1
      dsimp [q0]
      ring_nf
    simpa [hq] using! hadd'
  exact le_trans hinsert hfund

/-- On a nontrivial inner-product space, the global smoothness modulus of a strongly convex
function dominates its strong-convexity modulus. -/
lemma smoothness_modulus_dominates_strong_convexity_modulus
    [Nontrivial E]
    (hproblem : IsFastProximalGradientProblem f g XStar FOpt (toNNReal Lf))
    (hstrong : StrongConvexOn Set.univ (σ : ℝ) f) :
    (σ : ℝ) ≤ (Lf : ℝ) := by
  obtain ⟨u, hu⟩ : ∃ u : E, u ≠ 0 := exists_ne (0 : E)
  have hdescent :
      f u ≤
        f 0 +
          inner ℝ (∇ f 0) (u - 0) +
            ((Lf : ℝ) / 2) * ‖u - 0‖ ^ (2 : ℕ) := by
    -- The global `L_f`-smoothness field gives the upper quadratic model at the base point
    -- `0` and the comparison point `u`.
    simpa [PosReal.coe_toNNReal, norm_sub_rev] using
      (is_l_smooth_on_univ_descent_lemma hproblem.f_smooth 0 u)
  have hdefect_upper :
      f u - f 0 - inner ℝ (∇ f 0) (u - 0) ≤
        ((Lf : ℝ) / 2) * ‖u - 0‖ ^ (2 : ℕ) := by
    -- Rearranging the smoothness estimate isolates the linearization defect.
    linarith
  have hdefect_lower :
      ((σ : ℝ) / 2) * ‖u - 0‖ ^ (2 : ℕ) ≤
        f u - f 0 - inner ℝ (∇ f 0) (u - 0) :=
    strong_convexity_linearization_defect_lower_bound_real hproblem hstrong u 0
  have hnorm_sq_pos : 0 < ‖u - 0‖ ^ (2 : ℕ) := by
    -- The witness `u ≠ 0` gives a strictly positive quadratic factor, so the coefficients can be
    -- compared directly.
    simpa using pow_pos (norm_pos_iff.mpr hu) (2 : ℕ)
  nlinarith

omit [ProperSpace E] in
/-- Every optimizer of the fast proximal-gradient problem lies in the effective domain of `g`. -/
lemma vfista_optimal_point_mem_effective_domain
    (hproblem : IsFastProximalGradientProblem f g XStar FOpt (toNNReal Lf))
    (hxStar : xStar ∈ XStar) :
    xStar ∈ effective_domain g := by
  have hxStar_value :
      (f.toEReal + g) xStar = (FOpt : EReal) :=
    vfista_objective_eq_optimal_value_of_mem_optimal_set hproblem hxStar
  have hg_top : g xStar ≠ ⊤ := by
    intro hg_top
    have hFx_top : (f.toEReal + g) xStar = ⊤ := by
      rw [Pi.add_apply, Function.toEReal, hg_top]
      simp
    rw [hFx_top] at hxStar_value
    simp at hxStar_value
  exact mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hg_top)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] in
/-- At a point in the effective domain of the proper regularizer `g`, the composite objective
is the real sum `f x + (g x).toReal` cast to `EReal`. -/
lemma vfista_objective_eq_real_of_mem_effective_domain
    [IsProperExtendedRealFunction g]
    {x : E} (hx : x ∈ effective_domain g) :
    (f.toEReal + g) x = (((f x + (g x).toReal : ℝ)) : EReal) := by
  let hg_proper : IsProperExtendedRealFunction g := inferInstance
  have hgx_val :
      g x = (((g x).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (mem_effective_domain.mp hx).ne (hg_proper.ne_bot x)).symm
  -- Once `g x` is finite, the composite objective is just the sum of two real casts.
  rw [Pi.add_apply, Function.toEReal, hgx_val]
  simp

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] in
/-- At two points in the effective domain of the proper regularizer, the difference of
composite objectives is the extended-real cast of the difference of their real values. -/
lemma vfista_objective_diff_eq_coe_sub_of_mem_effective_domain
    [IsProperExtendedRealFunction g]
    {x z : E} (hx : x ∈ effective_domain g) (hz : z ∈ effective_domain g) :
    (f.toEReal + g) z - (f.toEReal + g) x = (((((f.toEReal + g) z).toReal - ((f.toEReal + g) x).toReal : ℝ)) : EReal) := by
  have hz_obj :
      (f.toEReal + g) z = (((f z + (g z).toReal : ℝ)) : EReal) :=
    vfista_objective_eq_real_of_mem_effective_domain hz
  have hx_obj :
      (f.toEReal + g) x = (((f x + (g x).toReal : ℝ)) : EReal) :=
    vfista_objective_eq_real_of_mem_effective_domain hx
  have hz_toReal :
      ((f.toEReal + g) z).toReal = f z + (g z).toReal := by
    rw [hz_obj, EReal.toReal_coe]
  have hx_toReal :
      ((f.toEReal + g) x).toReal = f x + (g x).toReal := by
    rw [hx_obj, EReal.toReal_coe]
  -- Rewrite both objective values through their finite real representatives before using
  -- the canonical `EReal` subtraction rule.
  rw [hz_toReal, hx_toReal, hz_obj, hx_obj]
  simp [EReal.coe_sub]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] in
/-- At a point in the effective domain of the proper regularizer, subtracting the real optimal
value from the real objective and casting to `EReal` gives the extended-real objective gap. -/
lemma vfista_objective_gap_eq_coe_sub_optimal_value_of_mem_effective_domain
    [IsProperExtendedRealFunction g]
    {x : E} (hx : x ∈ effective_domain g) :
    (((((f.toEReal + g) x).toReal - FOpt : ℝ)) : EReal) = (f.toEReal + g) x - (FOpt : EReal) := by
  have hx_obj :
      (f.toEReal + g) x = (((f x + (g x).toReal : ℝ)) : EReal) :=
    vfista_objective_eq_real_of_mem_effective_domain hx
  -- Rewrite the finite objective value and simplify the resulting `EReal` subtraction.
  rw [hx_obj, EReal.toReal_coe]
  simp [EReal.coe_sub]

/-- When the comparison point lies in the effective domain of the regularizer, the
strong-convexity proximal-gradient gap inequality holds for the real objective values. -/
lemma vfista_prox_gap_real_of_finite_values
    [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (hproblem : IsFastProximalGradientProblem f g XStar FOpt (toNNReal Lf))
    (hstrong : StrongConvexOn Set.univ (σ : ℝ) f)
    (x y : E) (hx : x ∈ effective_domain g) :
    let yI := interior_effective_domain_point_of_real f y
    let xPlus : E := T[Lf, f.toEReal, g] yI
    (((Lf : ℝ) / 2) * ‖x - xPlus‖ ^ (2 : ℕ) -
        (((Lf : ℝ) - (σ : ℝ)) / 2) * ‖x - y‖ ^ (2 : ℕ)) ≤
      ((f.toEReal + g) x).toReal - ((f.toEReal + g) xPlus).toReal := by
  let yI := interior_effective_domain_point_of_real f y
  let xPlus : E := T[Lf, f.toEReal, g] yI
  have hxPlus :
      xPlus ∈ effective_domain g := by
    -- The prox-gradient step at a real base point always lands in `effective_domain g`.
    simpa [xPlus, yI] using
      (prox_grad_operator_mem_effective_domain_g f.toEReal g Lf yI)
  have hgapE :
      (((((Lf : ℝ) / 2) * ‖x - xPlus‖ ^ (2 : ℕ) -
          (((Lf : ℝ) - (σ : ℝ)) / 2) * ‖x - y‖ ^ (2 : ℕ) : ℝ)) : EReal) ≤
        (f.toEReal + g) x - (f.toEReal + g) xPlus := by
    -- This is exactly the owner-level prox-gap inequality `(10.54)` specialized at `x` and `y`.
    simpa [yI, xPlus] using
      (vfista_prox_gap_strongly_convex hproblem hstrong x y)
  have hgapE' := hgapE
  -- Rewrite the finite objective difference into the canonical real subtraction before stripping
  -- the final coercion.
  rw [vfista_objective_diff_eq_coe_sub_of_mem_effective_domain hxPlus hx] at hgapE'
  -- Strip the final coercion to recover the real inequality used in `(10.56)`.
  exact EReal.coe_le_coe_iff.mp hgapE'

end

namespace ProximalGradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f : E → EReal} {Lf : NNReal} {σ : PosReal}

/-- If the real restriction of `f` is strongly convex on its effective domain and smooth
on its interior, its real linearization defect at an interior base point `y` is at least
`σ ‖x - y‖² / 2` for each `x` in the effective domain. -/
lemma strongConvex_realDefect_lowerBound
    (hstrong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun z ↦ (f z).toReal))
    (hsmooth :
      is_l_smooth_on (fun z ↦ (f z).toReal) (interior (effective_domain f)) Lf)
    {x : E} (hx : x ∈ effective_domain f)
    (y : interior (effective_domain f)) :
    ((σ : ℝ) / 2) * ‖x - (y : E)‖ ^ (2 : ℕ) ≤
      (f x).toReal - (f (y : E)).toReal -
        inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (x - (y : E)) := by
  have hy_diff : DifferentiableAt ℝ (fun z ↦ (f z).toReal) (y : E) :=
    (is_l_smooth_on_iff.mp hsmooth).1 _ y.2
  have hsupport :=
    hstrong.firstOrder_of_hasFDerivAt hy_diff.hasFDerivAt (interior_subset y.2) hx
  rw [HasGradientAt.fderiv_apply hy_diff.hasGradientAt] at hsupport
  linarith

/-- If `f` is nowhere bottom and its real restriction is strongly convex on its effective
domain and smooth on the interior, the extended-real defect at an interior base point `y`
is at least `σ ‖x - y‖² / 2` at each point `x` in the effective domain. -/
lemma strongConvex_defect_lowerBound
    (hstrong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun z ↦ (f z).toReal))
    (hf_ne_bot : ∀ z, f z ≠ ⊥)
    (hsmooth :
      is_l_smooth_on (fun z ↦ (f z).toReal) (interior (effective_domain f)) Lf)
    {x : E} (hx : x ∈ effective_domain f)
    (y : interior (effective_domain f)) :
    ((((σ : ℝ) / 2) * ‖x - (y : E)‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
      ℓ[f, x, y] := by
  have hreal :
      ((σ : ℝ) / 2) * ‖x - (y : E)‖ ^ (2 : ℕ) ≤
        (f x).toReal - (f (y : E)).toReal -
          inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (x - (y : E)) :=
    ProximalGradient.strongConvex_realDefect_lowerBound
      hstrong hsmooth hx y
  have hfx_val :
      f x = ((((f x).toReal : ℝ)) : EReal) := by
    exact (EReal.coe_toReal (mem_effective_domain.mp hx).ne (hf_ne_bot x)).symm
  have hfy_val :
      f (y : E) = ((((f (y : E)).toReal : ℝ)) : EReal) := by
    exact
      (EReal.coe_toReal (mem_effective_domain.mp (interior_subset y.2)).ne
        (hf_ne_bot (y : E))).symm
  -- Rewrite the extended-real defect once, then coerce the real inequality into `EReal`.
  rw [prox_gradient_linearization_defect_eq, hfx_val, hfy_val]
  simpa [EReal.coe_sub] using (EReal.coe_le_coe_iff.mpr hreal)

variable {g : E → EReal} {XStar : Set E} {FOpt : ℝ}
variable [hproblem : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf]
variable {α : ℝ} {x : ℕ → E} {L : ℕ → PosReal} {xStar : E}

/-- For a composite proximal-gradient trajectory with a constant or B2 stepsize rule and
strongly convex real smooth summand on its effective domain, the accepted upper model bounds
the optimum minus the successor objective using the actual step curvature and squared
distances to the minimizer. -/
lemma strongConvex_stepGap
    (hstrong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun z ↦ (f z).toReal))
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.SublinearRateStepsizeRule x L htraj α)
    (hxStar : xStar ∈ XStar)
    (k : ℕ) :
    (f + g) xStar - (f + g) (x (k + 1)) ≥
      (((((L k : ℝ) / 2) * ‖xStar - x (k + 1)‖ ^ (2 : ℕ) -
          (((L k : ℝ) - (σ : ℝ)) / 2) * ‖xStar - x k‖ ^ (2 : ℕ) : ℝ)) : EReal) := by
  let xk := proximal_gradient_trajectory_iterate htraj k
  have hrule_base :
      hproblem.ConstantOrBacktrackingB2StepsizeRule x L htraj :=
    hproblem.sublinearRateStepsizeRule_constantOrBacktrackingB2 hrule
  have haccepts :
      @proximal_gradient_backtracking_B2_accepts E _ _ _ f g
        hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ (L k) xk := by
    -- The constant-or-B2 rule supplies the accepted upper model.
    exact
      @proximal_gradient_constant_or_backtracking_B2_stepsize_accepts E _ _ _ f g Lf
        hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩
        hproblem.f_ne_bot
        hproblem.f_effective_domain_convex
        hproblem.g_effective_domain_subset_interior_f_effective_domain
        hproblem.f_toReal_smooth_on_interior_effective_domain
        x L
        htraj
        hrule_base
        k
  have hFxStar :
      (f + g) xStar = (FOpt : EReal) :=
    IsCompositeSmoothMinimizationProblem.objective_eq_optimalValue_of_mem_optimalSet hproblem hxStar
  have hFxStar_ne_top : (f + g) xStar ≠ ⊤ := by
    rw [hFxStar]
    simp
  have hfxStar_ne_top : f xStar ≠ ⊤ := by
    intro hfxStar_top
    have htop : (f + g) xStar = ⊤ := by
      rw [Pi.add_apply, hfxStar_top]
      exact EReal.top_add_of_ne_bot (hproblem.g_proper.ne_bot xStar)
    exact hFxStar_ne_top htop
  have hxStar_eff : xStar ∈ effective_domain f := by
    exact lt_of_le_of_ne le_top hfxStar_ne_top
  have hfund :
      (f + g) xStar - (f + g) (x (k + 1)) ≥
        (((((L k : ℝ) / 2) * ‖xStar - x (k + 1)‖ ^ (2 : ℕ) -
            ((L k : ℝ) / 2) * ‖xStar - x k‖ ^ (2 : ℕ) : ℝ)) : EReal) +
          ℓ[f, xStar, xk] := by
    -- Apply the fundamental proximal-gradient inequality at the optimizer.
    have hsucc := @proximal_gradient_trajectory_succ_eq_operator E _ _ _ f g
      hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x L htraj k
    simpa [xk, hsucc] using!
      (@fundamental_prox_grad_inequality E _ _ _ f g
        hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩
        xStar
        xk
        (L k)
        haccepts)
  have hlin :
      ((((σ : ℝ) / 2) * ‖xStar - x k‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
        ℓ[f, xStar, xk] := by
    -- Insert the strong-convexity lower bound for the linearization defect.
    simpa [xk] using!
      (ProximalGradient.strongConvex_defect_lowerBound
        (hstrong := hstrong)
        (hf_ne_bot := hproblem.f_ne_bot)
        (hsmooth := hproblem.f_toReal_smooth_on_interior_effective_domain)
        hxStar_eff
        xk)
  let q0 : ℝ :=
    ((L k : ℝ) / 2) * ‖xStar - x (k + 1)‖ ^ (2 : ℕ) -
      ((L k : ℝ) / 2) * ‖xStar - x k‖ ^ (2 : ℕ)
  have hinsert :
      (((((L k : ℝ) / 2) * ‖xStar - x (k + 1)‖ ^ (2 : ℕ) -
          (((L k : ℝ) - (σ : ℝ)) / 2) * ‖xStar - x k‖ ^ (2 : ℕ) : ℝ)) : EReal) ≤
        (((q0 : ℝ)) : EReal) + ℓ[f, xStar, xk] := by
    have hadd :
        ((((σ : ℝ) / 2) * ‖xStar - x k‖ ^ (2 : ℕ) : ℝ) : EReal) + (((q0 : ℝ)) : EReal) ≤
          ℓ[f, xStar, xk] + (((q0 : ℝ)) : EReal) := by
      simpa [add_comm] using add_le_add_right hlin ((((q0 : ℝ)) : EReal))
    have hadd' :
        (((q0 : ℝ)) : EReal) +
            ((((σ : ℝ) / 2) * ‖xStar - x k‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
          (((q0 : ℝ)) : EReal) + ℓ[f, xStar, xk] := by
      simpa [add_comm, add_left_comm, add_assoc] using hadd
    have hq :
        (((((L k : ℝ) / 2) * ‖xStar - x (k + 1)‖ ^ (2 : ℕ) -
            (((L k : ℝ) - (σ : ℝ)) / 2) * ‖xStar - x k‖ ^ (2 : ℕ) : ℝ)) : EReal) =
          (((q0 : ℝ)) : EReal) +
            ((((σ : ℝ) / 2) * ‖xStar - x k‖ ^ (2 : ℕ) : ℝ) : EReal) := by
      rw [← EReal.coe_add]
      congr 1
      dsimp [q0]
      ring_nf
    simpa [hq] using hadd'
  exact le_trans hinsert hfund

/-- For a composite proximal-gradient trajectory with a constant or B2 stepsize rule and
strongly convex real smooth summand on its effective domain, the real successor objective
gap is bounded by the difference of weighted squared distances to an optimizer. -/
lemma strongConvex_stepGap_real
    (hstrong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun z ↦ (f z).toReal))
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.SublinearRateStepsizeRule x L htraj α)
    (hxStar : xStar ∈ XStar)
    (k : ℕ) :
    ((f + g) (x (k + 1))).toReal - FOpt ≤
      (((L k : ℝ) - (σ : ℝ)) / 2) * ‖xStar - x k‖ ^ (2 : ℕ) -
        ((L k : ℝ) / 2) * ‖xStar - x (k + 1)‖ ^ (2 : ℕ) := by
  have hgapE :
      (((((L k : ℝ) / 2) * ‖xStar - x (k + 1)‖ ^ (2 : ℕ) -
          (((L k : ℝ) - (σ : ℝ)) / 2) * ‖xStar - x k‖ ^ (2 : ℕ) : ℝ)) : EReal) ≤
        (f + g) xStar - (f + g) (x (k + 1)) := by
    exact ProximalGradient.strongConvex_stepGap hstrong htraj hrule hxStar k
  have hxStar_value :
      (f + g) xStar = (FOpt : EReal) :=
    IsCompositeSmoothMinimizationProblem.objective_eq_optimalValue_of_mem_optimalSet hproblem hxStar
  have hxsucc_value :
      (f + g) (x (k + 1)) = (((((f + g) (x (k + 1))).toReal : ℝ)) : EReal) :=
    IsCompositeSmoothMinimizationProblem.nextObjective_eq_coe_toReal hproblem htraj k
  have hgap_real :
      (((L k : ℝ) / 2) * ‖xStar - x (k + 1)‖ ^ (2 : ℕ) -
          (((L k : ℝ) - (σ : ℝ)) / 2) * ‖xStar - x k‖ ^ (2 : ℕ)) ≤
        FOpt - ((f + g) (x (k + 1))).toReal := by
    rw [hxStar_value, hxsucc_value] at hgapE
    exact EReal.coe_le_coe_iff.mp (by simpa [EReal.coe_sub] using hgapE)
  -- Move the real successor objective gap to the left.
  nlinarith

end ProximalGradient

end

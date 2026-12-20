/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.MirrorDescent.BregmanForm
public import ReasLib.Analysis.Convex.Conjugate.Primal
import ReasLib.Analysis.Convex.Conjugate.Smooth
import ReasLib.Analysis.Convex.EuclideanSubdifferentialGradient
import ReasLib.Optimization.Proximal.Optimality

/-!
# Optimality conditions for a mirror descent step

Adding the indicator of the feasible set to the Bregman potential encodes
the constraint in an extended-real function. A feasible step minimizes the
update objective exactly when the current potential gradient minus the
scaled objective gradient belongs to the subdifferential of that function
at the step.

For a closed feasible set in a finite-dimensional real inner product space,
the step is the gradient of the constrained potential's primal Fenchel
conjugate at the same shifted gradient.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 9.
-/

public section

noncomputable section

universe u

open InnerProductSpace (toDualMap)
open scoped Gradient

namespace ReasLib.Optimization.Algorithms.MirrorDescent

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ω : E → EReal} {C : Set E} {σ : ℝ} {xk xNext gradf : E} {t : ℝ}

/-- For a Bregman potential `ω` and current iterate `xk` in the feasible set and
subdifferential domain, a feasible mirror-descent minimizer is characterized by the Riesz
functional of `∇(fun y ↦ (ω y).toReal) xk - t • gradf` belonging to the continuous-dual
subdifferential of `ω + δ_ C`. -/
lemma mirror_descent_step_isMinOn_iff_dual_mem_subdifferential_add_indicator
    (hω : IsBregmanPotentialOn ω C σ)
    (hxk : xk ∈ C ∩ subdifferential_domain ω) :
    (xNext ∈ C ∧
      IsMinOn (mirror_descent_update_objective (fun y ↦ (ω y).toReal) xk gradf t) C xNext) ↔
      toDualMap ℝ E (∇ (fun y ↦ (ω y).toReal) xk - t • gradf) ∈
        strongDualSubdifferential (ω + δ_ C) xNext := by
  let fTilde : E → EReal := ω + δ_ C
  let g0 : E := ∇ (fun y ↦ (ω y).toReal) xk - t • gradf
  have hfTilde_proper : IsProperExtendedRealFunction fTilde :=
    hω.add_indicator_proper_of_mem hxk.1
  have hdomain : effective_domain fTilde = C :=
    hω.effectiveDomain_add_indicator
  constructor
  · intro hstep
    -- Rewrite Bregman objective comparisons as support inequalities for `ω + δ_ C`.
    rcases
        (isMinOn_mirror_descent_update_objective_iff_isMinOn_bregman_form
          ω C xk xNext gradf t).1 hstep with
      ⟨hxNext, hmin⟩
    have hsupport :
        xNext ∈ effective_domain fTilde ∧
          ∀ y ∈ effective_domain fTilde,
            ((inner ℝ g0 (y - xNext) : ℝ) : EReal) ≤ fTilde y - fTilde xNext := by
      rw [isMinOn_iff] at hmin
      refine ⟨by simpa [fTilde, hdomain] using hxNext, ?_⟩
      intro y hy
      have hyC : y ∈ C := by simpa [fTilde, hdomain] using hy
      exact
        (constrainedPotentialGap_iff_bregmanComparison
          (ω := ω) (C := C) (σ := σ) (xk := xk) (xNext := xNext)
          (gradf := gradf) (t := t) hω hxNext hyC).2
          (hmin y hyC)
    have hsupport_shift :
        xNext ∈ effective_domain fTilde ∧
          ∀ y ∈ effective_domain fTilde,
            (((inner ℝ ((xNext + g0) - xNext) (y - xNext) : ℝ)) : EReal) ≤
              fTilde y - fTilde xNext := by
      refine ⟨hsupport.1, ?_⟩
      intro y hy
      simpa using hsupport.2 y hy
    have hsub :
        toDualMap ℝ E g0 ∈ strongDualSubdifferential fTilde xNext := by
      simpa [fTilde, g0] using
        (toDualMap_sub_mem_strongDualSubdifferential_iff_forall_inner_le
          fTilde hfTilde_proper (xNext + g0) xNext).2 hsupport_shift
    simpa [fTilde, g0] using hsub
  · intro hsub
    -- Recover feasibility from the effective domain of `ω + δ_ C`.
    have hsupport_shift :
        xNext ∈ effective_domain fTilde ∧
          ∀ y ∈ effective_domain fTilde,
            (((inner ℝ ((xNext + g0) - xNext) (y - xNext) : ℝ)) : EReal) ≤
              fTilde y - fTilde xNext := by
      exact
        (toDualMap_sub_mem_strongDualSubdifferential_iff_forall_inner_le
          fTilde hfTilde_proper (xNext + g0) xNext).1
          (by simpa [fTilde, g0] using hsub)
    have hsupport :
        xNext ∈ effective_domain fTilde ∧
          ∀ y ∈ effective_domain fTilde,
            ((inner ℝ g0 (y - xNext) : ℝ) : EReal) ≤ fTilde y - fTilde xNext := by
      refine ⟨hsupport_shift.1, ?_⟩
      intro y hy
      simpa using hsupport_shift.2 y hy
    rcases hsupport with ⟨hxNext_eff, hsupport⟩
    have hxNext : xNext ∈ C := by simpa [fTilde, hdomain] using hxNext_eff
    have hbreg :
        xNext ∈ C ∧ IsMinOn (fun x ↦ inner ℝ (t • gradf) x + B[ω] x xk) C xNext := by
      refine ⟨hxNext, ?_⟩
      rw [isMinOn_iff]
      intro y hy
      have hy_eff : y ∈ effective_domain fTilde := by
        simpa [fTilde, hdomain] using hy
      exact
        (constrainedPotentialGap_iff_bregmanComparison
          (ω := ω) (C := C) (σ := σ) (xk := xk) (xNext := xNext)
          (gradf := gradf) (t := t) hω hxNext hy).1
          (hsupport y hy_eff)
    exact
      (isMinOn_mirror_descent_update_objective_iff_isMinOn_bregman_form
        ω C xk xNext gradf t).2 hbreg

/-- For a Bregman potential `ω` on a closed set `C` and `xk` in `C` and the
subdifferential domain of `ω`, a feasible mirror-descent minimizer is precisely the gradient
of the real part of the primal conjugate of `ω + δ_ C` at
`∇(fun y ↦ (ω y).toReal) xk - t • gradf`. -/
theorem mirror_descent_step_isMinOn_iff_eq_gradient_conjugate_add_indicator
    (hC_closed : IsClosed C)
    (hω : IsBregmanPotentialOn ω C σ)
    (hxk : xk ∈ C ∩ subdifferential_domain ω) :
    (xNext ∈ C ∧
      IsMinOn (mirror_descent_update_objective (fun y ↦ (ω y).toReal) xk gradf t) C xNext) ↔
      xNext =
        ∇ (fun y ↦ (conjugate_function_primal (ω + δ_ C) y).toReal)
          (∇ (fun y ↦ (ω y).toReal) xk - t • gradf) := by
  let fTilde : E → EReal := ω + δ_ C
  let g0 : E := ∇ (fun y ↦ (ω y).toReal) xk - t • gradf
  have hfTilde_pkg :=
    IsBregmanPotentialOn.add_indicator_properClosedConvex hC_closed hω hxk
  have hfTilde_proper : IsProperExtendedRealFunction fTilde := hfTilde_pkg.1
  have hfTilde_closed : LowerSemicontinuous fTilde := hfTilde_pkg.2.1
  have hfTilde_convex : is_convex_function fTilde := hfTilde_pkg.2.2
  have hfTilde_strong :
      StrongConvexOn (effective_domain fTilde) σ (fun x ↦ (fTilde x).toReal) := by
    -- The constrained-potential owner theorem packages the stored strong convexity of `ω`.
    simpa [fTilde] using hω.strongConvexOn_add_indicator
  have hfinite_dual :
      ∀ y : Module.Dual ℝ E,
        conjugate_function fTilde y ≠ ⊥ ∧ conjugate_function fTilde y < ⊤ :=
    conjugate_function.finite_of_strongConvexOn
      hω.sigma_pos hfTilde_proper hfTilde_closed hfTilde_strong
  have hfinite_primal :
      ∀ y : E, conjugate_function_primal fTilde y ≠ ⊥ ∧ conjugate_function_primal fTilde y < ⊤ := by
    intro y
    constructor
    · change conjugate_function fTilde (toDualMap ℝ E y) ≠ ⊥
      exact (hfinite_dual (toDualMap ℝ E y)).1
    · change conjugate_function fTilde (toDualMap ℝ E y) < ⊤
      exact (hfinite_dual (toDualMap ℝ E y)).2
  have hconv_primal :
      ConvexOn ℝ Set.univ (fun y : E ↦ (conjugate_function_primal fTilde y).toReal) := by
    have hconv_eff :
        ConvexOn ℝ (effective_domain (conjugate_function_primal fTilde)) (fun y : E ↦ (conjugate_function_primal fTilde y).toReal) :=
      convexOn_toReal_of_is_convex_function
        (f := conjugate_function_primal fTilde) (conjugate_function_convex fTilde)
        (fun y _ ↦ (hfinite_primal y).1)
    have hdom_univ : effective_domain (conjugate_function_primal fTilde) = Set.univ := by
      ext y
      constructor
      · intro _
        simp
      · intro _
        exact (hfinite_primal y).2
    simpa [hdom_univ] using hconv_eff
  have hdiff_primal :
      DifferentiableAt ℝ (fun y : E ↦ (conjugate_function_primal fTilde y).toReal) g0 :=
    conjugate_function_primal.differentiableAt_of_proper_closed_strongConvexOn
      hω.sigma_pos hfTilde_proper hfTilde_closed hfTilde_strong g0
  have hsingleton :
      euclideanSubdifferentialAt (fun y : E ↦ (conjugate_function_primal fTilde y).toReal) g0 =
        {∇ (fun y : E ↦ (conjugate_function_primal fTilde y).toReal) g0} :=
    euclideanSubdifferentialAt_eq_singleton_gradient_of_differentiableAt
      hconv_primal hdiff_primal
  constructor
  · intro hstep
    have hsub_strong :
        toDualMap ℝ E g0 ∈ strongDualSubdifferential fTilde xNext := by
      -- First pass through the already-established mirror-step/subgradient bridge.
      simpa [fTilde, g0] using
        (mirror_descent_step_isMinOn_iff_dual_mem_subdifferential_add_indicator
          (ω := ω) (C := C) (σ := σ) (xk := xk) (xNext := xNext)
          (gradf := gradf) (t := t) hω hxk).1 hstep
    have hsub_owner :
        (toDualMap ℝ E g0 : Module.Dual ℝ E) ∈ ∂ fTilde(xNext) := by
      simpa [mem_strongDualSubdifferential] using hsub_strong
    have heval_conj :
        Module.Dual.eval ℝ E xNext ∈
          ∂ (conjugate_function fTilde)(toDualMap ℝ E g0) :=
      eval_mem_subdifferential_conjugate_of_mem_subdifferential
        hfTilde_proper hsub_owner
    have hsub_primal :
        xNext ∈ euclideanSubdifferentialAt (fun y : E ↦ (conjugate_function_primal fTilde y).toReal) g0 :=
      (conjugate_function_primal.eval_mem_iff_euclideanSubdifferentialAt
        hfTilde_proper hfTilde_closed hfTilde_convex hfinite_primal).1 heval_conj
    -- The Euclidean subdifferential is the singleton conjugate gradient.
    simpa [fTilde, g0, hsingleton] using hsub_primal
  · intro hxEq
    have hxEq' :
        xNext = ∇ (fun y : E ↦ (conjugate_function_primal fTilde y).toReal) g0 := by
      simpa [fTilde, g0] using hxEq
    have hsub_primal :
        xNext ∈ euclideanSubdifferentialAt (fun y : E ↦ (conjugate_function_primal fTilde y).toReal) g0 := by
      rw [hsingleton]
      simp [hxEq']
    have heval_conj :
        Module.Dual.eval ℝ E xNext ∈
          ∂ (conjugate_function fTilde)(toDualMap ℝ E g0) :=
      (conjugate_function_primal.eval_mem_iff_euclideanSubdifferentialAt
        hfTilde_proper hfTilde_closed hfTilde_convex hfinite_primal).2 hsub_primal
    have hsub_owner :
        (toDualMap ℝ E g0 : Module.Dual ℝ E) ∈ ∂ fTilde(xNext) :=
      mem_subdifferential_of_eval_mem_subdifferential_conjugate
        hfTilde_proper hfTilde_closed hfTilde_convex heval_conj
    have hsub_strong :
        toDualMap ℝ E g0 ∈ strongDualSubdifferential fTilde xNext := by
      simpa [mem_strongDualSubdifferential] using hsub_owner
    -- Apply the constrained subgradient criterion to recover the feasible minimizer.
    exact
      (mirror_descent_step_isMinOn_iff_dual_mem_subdifferential_add_indicator
        (ω := ω) (C := C) (σ := σ) (xk := xk) (xNext := xNext)
        (gradf := gradf) (t := t) hω hxk).2
        (by simpa [fTilde, g0] using hsub_strong)

end ReasLib.Optimization.Algorithms.MirrorDescent

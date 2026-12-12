/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
-/

module
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
public import ReasLib.Analysis.Calculus.LinearizationDefect
public import ReasLib.Analysis.Convex.FunctionScaling
public import ReasLib.Optimization.Algorithms.ProximalGradient.Backtracking
public import ReasLib.Optimization.Algorithms.ProximalGradient.Iteration
public import ReasLib.Optimization.Algorithms.ProximalGradient.Stepsize
public import ReasLib.Optimization.Algorithms.Stepsize.ProximalGradient
public import ReasLib.Optimization.Optimality.CompositeObjective
public import ReasLib.Optimization.Proximal.MoreauEnvelope
public import ReasLib.Optimization.Proximal.Optimality
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Descent for extended-real proximal gradient

The proximal-gradient step enters the effective domain of the penalty
and stays in the interior of the smooth term's domain under the domain
inclusion assumption. Proximal support and a quadratic upper model give
a comparison inequality for the extended-real objective, with real
gap estimates at finite objective values.

For constant curvature above half the smoothness bound or B1
backtracking, the objective is nonincreasing. Strict decrease at a
feasible iterate is equivalent to a nonzero gradient mapping.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

noncomputable section

universe u

open scoped Gradient

public section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable (f g : E → EReal) (Lf : NNReal)
variable [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
variable [Fact (is_convex_function g)] (hf_ne_bot : ∀ y, f y ≠ ⊥)
variable (hf_effective_domain_convex : Convex ℝ (effective_domain f))
variable (hg_effective_domain_subset_interior_f_effective_domain :
  effective_domain g ⊆ interior (effective_domain f))
variable (hf_toReal_smooth_on_interior_effective_domain :
  is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)


/- Domain preservation, proximal support, and smooth descent for EReal prox-gradient steps. -/

-- Proof sketch: let `x⁺ = T[L, f, g] x`. Apply the Chapter 5 descent lemma to
-- `(fun y ↦ (f y).toReal)` at `x` and `x⁺`, use the prox optimality inequality for the scaled
-- function `(1 / L) • g` to control the linear term by `g x - g x⁺ - L ‖x - x⁺‖²`, and then
-- rewrite the result in terms of `f + g` and the residual
-- `L • (x - x⁺) = G_L^{f,g}(x)`.
/-- the prox-gradient update lies in the effective domain of `g`. -/
lemma prox_grad_operator_mem_effective_domain_g
    (L : PosReal)
    (x : interior (effective_domain f)) :
    T[L, f, g] x ∈ effective_domain g := by
  let hg_closed : LowerSemicontinuous g := Fact.out
  let hg_convex : is_convex_function g := Fact.out
  let hg_scaled :=
    scaled_function_proper_closed_convex_of_pos g inferInstance hg_closed hg_convex (1 / L)
  have hprox :
      prox[((((1 / L : PosReal) : EReal) • g))]
        ((x : E) - (1 / L : ℝ) • ∇ (fun y ↦ (f y).toReal) (x : E)) =
          {T[L, f, g] x} := by
    -- Expand the Chapter 10 prox-grad operator back to the singleton proximal step.
    simpa [proximal_gradient_step] using prox_grad_operator_eq_singleton f g L x
  rcases prox_singleton_implies_effective_domain_and_inner_support
      ((((1 / L : PosReal) : EReal) • g))
      hg_scaled.1
      hg_scaled.2.2
      ((x : E) - (1 / L : ℝ) • ∇ (fun y ↦ (f y).toReal) (x : E))
      (T[L, f, g] x)
      hprox with
    ⟨hxPlus_eff_scaled, _⟩
  -- Finiteness for the scaled penalty is equivalent to finiteness for `g` itself.
  exact
    (mem_effective_domain_scaled_function_iff g (1 / L) inferInstance (T[L, f, g] x)).mp
      hxPlus_eff_scaled

include hf_ne_bot hf_effective_domain_convex
  hg_effective_domain_subset_interior_f_effective_domain
  hf_toReal_smooth_on_interior_effective_domain

/-- the prox-gradient update stays in the interior of `dom(f)`. -/
lemma prox_grad_operator_mem_interior_effective_domain_f
    (L : PosReal)
    (x : interior (effective_domain f)) :
    T[L, f, g] x ∈ interior (effective_domain f) := by
  -- The standing domain inclusion upgrades the previous `dom(g)` finiteness to `int(dom(f))`.
  exact
    hg_effective_domain_subset_interior_f_effective_domain
      (prox_grad_operator_mem_effective_domain_g f g L x)

omit hf_ne_bot hf_effective_domain_convex
  hg_effective_domain_subset_interior_f_effective_domain
  hf_toReal_smooth_on_interior_effective_domain in
/-- At a base point in the effective domain of `g`, the proximal support inequality bounds
the smooth linear term by the penalty decrease minus `L` times the squared step norm. -/
lemma prox_grad_linear_term_le_toReal
    (L : PosReal)
    (x : interior (effective_domain f))
    (hxg : (x : E) ∈ effective_domain g) :
    inner ℝ (∇ (fun y ↦ (f y).toReal) (x : E)) (T[L, f, g] x - (x : E)) ≤
      -(L : ℝ) * ‖T[L, f, g] x - (x : E)‖ ^ (2 : ℕ) +
        (g (x : E)).toReal - (g (T[L, f, g] x)).toReal := by
  let xPlus : E := T[L, f, g] x
  let z : E := (x : E) - (1 / L : ℝ) • ∇ (fun y ↦ (f y).toReal) (x : E)
  let hg_convex : is_convex_function g := Fact.out
  let hg_proper : IsProperExtendedRealFunction g := inferInstance
  have hprox : prox[((((1 / L : PosReal) : EReal) • g))] z = {xPlus} := by
    -- The prox-gradient step is exactly the singleton proximal point of `(1 / L) g`.
    simpa [xPlus, z, proximal_gradient_step] using prox_grad_operator_eq_singleton f g L x
  rcases scaled_prox_singleton_support_of_proper_convex
      g (1 / L) inferInstance hg_convex z xPlus hprox with
    ⟨hxPlus_eff, hsupport⟩
  have hx_val :
      g (x : E) = (((g (x : E)).toReal : ℝ) : EReal) := by
    exact (EReal.coe_toReal (mem_effective_domain.mp hxg).ne (hg_proper.ne_bot _)).symm
  have hxPlus_val :
      g xPlus = (((g xPlus).toReal : ℝ) : EReal) := by
    exact (EReal.coe_toReal (mem_effective_domain.mp hxPlus_eff).ne (hg_proper.ne_bot _)).symm
  have hsupport_real :
      inner ℝ ((1 / (1 / L : PosReal) : ℝ) • (z - xPlus)) ((x : E) - xPlus) ≤
        (g (x : E)).toReal - (g xPlus).toReal := by
    have hsupportE := hsupport (x : E) hxg
    rw [hx_val, hxPlus_val] at hsupportE
    have hsupportE' :
        (((inner ℝ ((1 / (1 / L : PosReal) : ℝ) • (z - xPlus)) ((x : E) - xPlus) : ℝ)) :
            EReal) ≤
          ((((g (x : E)).toReal - (g xPlus).toReal : ℝ)) : EReal) := by
      simpa [EReal.coe_sub] using hsupportE
    exact EReal.coe_le_coe_iff.mp hsupportE'
  have hLinv : (1 / (1 / L : PosReal) : ℝ) = (L : ℝ) := by
    simp [PosReal.coe_inv]
  have hleft :
      inner ℝ ((1 / (1 / L : PosReal) : ℝ) • (z - xPlus)) ((x : E) - xPlus) =
        (L : ℝ) * ‖(x : E) - xPlus‖ ^ (2 : ℕ) -
          inner ℝ (∇ (fun y ↦ (f y).toReal) (x : E)) ((x : E) - xPlus) := by
    -- Expanding the forward point `z` isolates the residual square and the linear gradient term.
    have hz_sub :
        z - xPlus = ((x : E) - xPlus) - (1 / L : ℝ) • ∇ (fun y ↦ (f y).toReal) (x : E) := by
      dsimp [z]
      abel
    rw [hLinv, hz_sub, smul_sub, inner_sub_left]
    have hnorm :
        inner ℝ ((L : ℝ) • ((x : E) - xPlus)) ((x : E) - xPlus) =
          (L : ℝ) * ‖(x : E) - xPlus‖ ^ (2 : ℕ) := by
      calc
        inner ℝ ((L : ℝ) • ((x : E) - xPlus)) ((x : E) - xPlus) =
            (starRingEnd ℝ) (L : ℝ) * inner ℝ ((x : E) - xPlus) ((x : E) - xPlus) := by
          rw [inner_smul_left]
        _ = (L : ℝ) * ‖(x : E) - xPlus‖ ^ (2 : ℕ) := by
          simp [real_inner_self_eq_norm_sq]
    have hgrad :
        inner ℝ ((L : ℝ) • ((1 / L : ℝ) • ∇ (fun y ↦ (f y).toReal) (x : E))) ((x : E) - xPlus) =
          inner ℝ (∇ (fun y ↦ (f y).toReal) (x : E)) ((x : E) - xPlus) := by
      rw [smul_smul]
      have hcancel : ((L : ℝ) * (1 / L : ℝ)) = 1 := by
        field_simp [show (L : ℝ) ≠ 0 by exact (PosReal.coe_pos L).ne']
      rw [hcancel, one_smul]
    rw [hnorm, hgrad]
  have haux :
      -inner ℝ (∇ (fun y ↦ (f y).toReal) (x : E)) ((x : E) - xPlus) ≤
        -(L : ℝ) * ‖(x : E) - xPlus‖ ^ (2 : ℕ) +
          (g (x : E)).toReal - (g xPlus).toReal := by
    rw [hleft] at hsupport_real
    linarith
  have hdir :
      inner ℝ (∇ (fun y ↦ (f y).toReal) (x : E)) (xPlus - (x : E)) =
        -inner ℝ (∇ (fun y ↦ (f y).toReal) (x : E)) ((x : E) - xPlus) := by
    have hsub : xPlus - (x : E) = -((x : E) - xPlus) := by
      abel
    rw [hsub, inner_neg_right]
  -- Replace `xPlus - x` by the negative residual and use symmetry of the norm.
  simpa [xPlus, hdir, norm_sub_rev] using haux

omit hf_ne_bot hf_effective_domain_convex
  hg_effective_domain_subset_interior_f_effective_domain
  hf_toReal_smooth_on_interior_effective_domain in
/-- The squared norm of the gradient mapping is the squared residual norm
scaled by `L^2`. -/
lemma gradient_mapping_norm_sq_eq_residual_sq
    (L : PosReal)
    (x : interior (effective_domain f)) :
    ‖G[L, f, g] x‖ ^ (2 : ℕ) =
      (L : ℝ) ^ (2 : ℕ) * ‖((x : E) - T[L, f, g] x)‖ ^ (2 : ℕ) := by
  -- Expand `G_L(x) = L • (x - T_L(x))` and square the norm.
  rw [gradient_mapping_apply, norm_smul, Real.norm_eq_abs, abs_of_pos L.2, pow_two, pow_two]
  ring

/-- If `g` is proper, closed, and convex; `effective_domain f` is convex;
`effective_domain g ⊆ interior (effective_domain f)`; and `(fun y ↦ (f y).toReal)` is
`L_f`-smooth on `interior (effective_domain f)`, then for every positive stepsize `L` the
composite objective `F = f + g` decreases along one prox-grad step by at least
`((L - L_f / 2) / L^2) ‖G_L^{f,g}(x)‖²`. -/
theorem prox_grad_sufficient_decrease
    (L : PosReal)
    (x : interior (effective_domain f)) :
    (f + g) (x : E) - (f + g) (T[L, f, g] x) ≥
      ((((L : ℝ) - (Lf : ℝ) / 2) / (L : ℝ) ^ (2 : ℕ) *
          ‖G[L, f, g] x‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  let xPlus : E := T[L, f, g] x
  let hg_proper : IsProperExtendedRealFunction g := inferInstance
  have hx_eff_f : (x : E) ∈ effective_domain f := interior_subset x.property
  have hxPlus_int_f :
      xPlus ∈ interior (effective_domain f) :=
    prox_grad_operator_mem_interior_effective_domain_f
      f g Lf hf_ne_bot hf_effective_domain_convex
      hg_effective_domain_subset_interior_f_effective_domain
      hf_toReal_smooth_on_interior_effective_domain L x
  have hxPlus_eff_f : xPlus ∈ effective_domain f := interior_subset hxPlus_int_f
  have hxPlus_eff_g : xPlus ∈ effective_domain g :=
    prox_grad_operator_mem_effective_domain_g f g L x
  by_cases hxg : (x : E) ∈ effective_domain g
  · have hfx_val :
        f (x : E) = (((f (x : E)).toReal : ℝ) : EReal) := by
      exact (EReal.coe_toReal (mem_effective_domain.mp hx_eff_f).ne (hf_ne_bot _)).symm
    have hfxPlus_val :
        f xPlus = (((f xPlus).toReal : ℝ) : EReal) := by
      exact (EReal.coe_toReal (mem_effective_domain.mp hxPlus_eff_f).ne (hf_ne_bot _)).symm
    have hgx_val :
        g (x : E) = (((g (x : E)).toReal : ℝ) : EReal) := by
      exact (EReal.coe_toReal (mem_effective_domain.mp hxg).ne (hg_proper.ne_bot _)).symm
    have hgxPlus_val :
        g xPlus = (((g xPlus).toReal : ℝ) : EReal) := by
      exact (EReal.coe_toReal (mem_effective_domain.mp hxPlus_eff_g).ne (hg_proper.ne_bot _)).symm
    have hdescent :
        (f xPlus).toReal ≤
          (f (x : E)).toReal +
            inner ℝ (∇ (fun y ↦ (f y).toReal) (x : E)) (xPlus - (x : E)) +
            ((Lf : ℝ) / 2) * ‖xPlus - (x : E)‖ ^ (2 : ℕ) := by
      -- Apply the smooth descent lemma at `x` and the realized successor `xPlus`.
      simpa [xPlus, norm_sub_rev] using
        (is_l_smooth_on_descent_lemma
          hf_effective_domain_convex.interior
          hf_toReal_smooth_on_interior_effective_domain
          x.property
          hxPlus_int_f)
    have hlinear :
        inner ℝ (∇ (fun y ↦ (f y).toReal) (x : E)) (xPlus - (x : E)) ≤
          -(L : ℝ) * ‖xPlus - (x : E)‖ ^ (2 : ℕ) +
            (g (x : E)).toReal - (g xPlus).toReal := by
      -- The singleton support inequality controls the linear model error.
      simpa [xPlus] using
        (prox_grad_linear_term_le_toReal f g L x hxg)
    have hgap_real :
        ((L : ℝ) - (Lf : ℝ) / 2) * ‖xPlus - (x : E)‖ ^ (2 : ℕ) ≤
          (f (x : E)).toReal + (g (x : E)).toReal -
            ((f xPlus).toReal + (g xPlus).toReal) := by
      -- Adding the two real inequalities yields the exact one-step objective gap.
      linarith
    have hcoeff_real :
        (((L : ℝ) - (Lf : ℝ) / 2) / (L : ℝ) ^ (2 : ℕ) * ‖G[L, f, g] x‖ ^ (2 : ℕ)) =
          ((L : ℝ) - (Lf : ℝ) / 2) * ‖xPlus - (x : E)‖ ^ (2 : ℕ) := by
      rw [gradient_mapping_norm_sq_eq_residual_sq f g L x]
      have hL0 : (L : ℝ) ≠ 0 := (PosReal.coe_pos L).ne'
      rw [pow_two]
      have hnorm :
          ‖(x : E) - T[L, f, g] x‖ ^ (2 : ℕ) = ‖xPlus - (x : E)‖ ^ (2 : ℕ) := by
        simp [xPlus, norm_sub_rev]
      rw [hnorm]
      field_simp [hL0]
    have hFx :
        (f + g) (x : E) = ((((f (x : E)).toReal + (g (x : E)).toReal : ℝ)) : EReal) := by
      -- On the finite branch, the pointwise sum is the sum of two finite real values.
      rw [Pi.add_apply, hfx_val, hgx_val]
      exact (EReal.coe_add (f (x : E)).toReal (g (x : E)).toReal).symm
    have hFxPlus :
        (f + g) xPlus = ((((f xPlus).toReal + (g xPlus).toReal : ℝ)) : EReal) := by
      rw [Pi.add_apply, hfxPlus_val, hgxPlus_val]
      exact (EReal.coe_add (f xPlus).toReal (g xPlus).toReal).symm
    have hFgap :
        (f + g) (x : E) - (f + g) xPlus =
          ((((f (x : E)).toReal + (g (x : E)).toReal) -
              ((f xPlus).toReal + (g xPlus).toReal) : ℝ) : EReal) := by
      rw [hFx, hFxPlus, EReal.coe_sub]
    rw [hFgap, hcoeff_real]
    exact EReal.coe_le_coe_iff.mpr hgap_real
  · have hgx_top : g (x : E) = ⊤ := by
      rw [mem_effective_domain] at hxg
      exact le_antisymm le_top (not_lt.mp hxg)
    have hfxPlus_val :
        f xPlus = (((f xPlus).toReal : ℝ) : EReal) := by
      exact (EReal.coe_toReal (mem_effective_domain.mp hxPlus_eff_f).ne (hf_ne_bot _)).symm
    have hgxPlus_val :
        g xPlus = (((g xPlus).toReal : ℝ) : EReal) := by
      exact (EReal.coe_toReal (mem_effective_domain.mp hxPlus_eff_g).ne (hg_proper.ne_bot _)).symm
    have hFx_top : (f + g) (x : E) = ⊤ := by
      -- Outside `dom(g)`, the pointwise sum value is `⊤` because `f` never takes the value `⊥`.
      rw [Pi.add_apply, hgx_top]
      exact EReal.add_top_of_ne_bot (hf_ne_bot (x : E))
    have hFxPlus :
        (f + g) xPlus = ((((f xPlus).toReal + (g xPlus).toReal : ℝ)) : EReal) := by
      rw [Pi.add_apply, hfxPlus_val, hgxPlus_val]
      exact (EReal.coe_add (f xPlus).toReal (g xPlus).toReal).symm
    rw [hFx_top, hFxPlus, EReal.top_sub_coe]
    exact le_top

end

public section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable (f g : E → EReal) (Lf : NNReal)
variable [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
variable [Fact (is_convex_function g)]
variable (hg_effective_domain_subset_interior_f_effective_domain :
  effective_domain g ⊆ interior (effective_domain f))
variable (s : PosReal) (γ : ProximalGradientBacktrackingDecreaseFraction)
variable (η : ProximalGradientBacktrackingGrowthFactor) (x : effective_domain g)

/-- At a point of the effective domain of a proper lower semicontinuous convex penalty `g`,
the proximal-gradient step decreases the composite objective by at least
`((L - Lf / 2) / L^2) ‖G_L(x)‖²` when the smooth term has convex effective domain,
never takes the value `⊥`, and is `Lf`-smooth on the interior containing `dom(g)`. -/
theorem ProximalGradient.sufficient_decrease_on_dom_g
    (hf_ne_bot : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hf_toReal_smooth_on_interior_effective_domain :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    (L : PosReal) :
    let xInterior : interior (effective_domain f) :=
      ⟨(x : E), hg_effective_domain_subset_interior_f_effective_domain x.property⟩
    ((((L : ℝ) - (Lf : ℝ) / 2) / (L : ℝ) ^ (2 : ℕ) *
        ‖G[L, f, g] xInterior‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
      (f + g) (x : E) -
        (f + g) (T[L, f, g] xInterior) := by
  dsimp only
  exact prox_grad_sufficient_decrease f g Lf hf_ne_bot hf_effective_domain_convex
    hg_effective_domain_subset_interior_f_effective_domain
    hf_toReal_smooth_on_interior_effective_domain L
    ⟨(x : E), hg_effective_domain_subset_interior_f_effective_domain x.property⟩

/-- For the B1 sufficient-decrease test with fraction `γ`, a positive trial curvature
`L ≥ Lf / (2 * (1 - γ))` is accepted at `x ∈ dom(g)` under the hypotheses of
`ProximalGradient.sufficient_decrease_on_dom_g`. -/
theorem ProximalGradient.B1.accepts_of_threshold_le
    (hf_ne_bot : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hf_toReal_smooth_on_interior_effective_domain :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    (L : PosReal)
    (hthreshold : (Lf : ℝ) / (2 * (1 - (γ : ℝ))) ≤ (L : ℝ)) :
    proximal_gradient_backtracking_accepts
      f g γ L
      hg_effective_domain_subset_interior_f_effective_domain x := by
  let xInterior : interior (effective_domain f) :=
    ⟨(x : E), hg_effective_domain_subset_interior_f_effective_domain x.property⟩
  have hdecrease :
      ((((L : ℝ) - (Lf : ℝ) / 2) / (L : ℝ) ^ (2 : ℕ) *
          ‖G[L, f, g] xInterior‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
        (f + g) (x : E) -
          (f + g) (T[L, f, g] xInterior) := by
    simpa [xInterior] using
      ProximalGradient.sufficient_decrease_on_dom_g
        f g Lf
        hg_effective_domain_subset_interior_f_effective_domain
        x
        hf_ne_bot
        hf_effective_domain_convex
        hf_toReal_smooth_on_interior_effective_domain
        L
  let residual : ℝ := ‖G[L, f, g] xInterior‖ ^ (2 : ℕ)
  have hresidual_nonneg : 0 ≤ residual := by
    -- The squared norm factor is nonnegative, so coefficient comparison lifts through it.
    dsimp [residual]
    positivity
  have hL_pos : 0 < (L : ℝ) := L.2
  have hL_sq_nonneg : 0 ≤ (L : ℝ) ^ (2 : ℕ) := by
    positivity
  have hγ_lt_one : (γ : ℝ) < 1 := γ.2
  have hdenom_pos : 0 < 2 * (1 - (γ : ℝ)) := by
    nlinarith
  have hthreshold_mul : (Lf : ℝ) ≤ (L : ℝ) * (2 * (1 - (γ : ℝ))) := by
    exact (div_le_iff₀ hdenom_pos).1 hthreshold
  have hlinear :
      (γ : ℝ) * (L : ℝ) ≤ (L : ℝ) - (Lf : ℝ) / 2 := by
    nlinarith
  have hscaled :
      ((γ : ℝ) * (L : ℝ) * residual) ≤
        (((L : ℝ) - (Lf : ℝ) / 2) * residual) := by
    exact mul_le_mul_of_nonneg_right hlinear hresidual_nonneg
  have hdiv :
      (((γ : ℝ) * (L : ℝ) * residual) / (L : ℝ) ^ (2 : ℕ)) ≤
        ((((L : ℝ) - (Lf : ℝ) / 2) * residual) / (L : ℝ) ^ (2 : ℕ)) := by
    exact div_le_div_of_nonneg_right hscaled hL_sq_nonneg
  have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
  have hcoeff_real :
      ((γ : ℝ) / (L : ℝ)) * residual ≤
        (((L : ℝ) - (Lf : ℝ) / 2) / (L : ℝ) ^ (2 : ℕ)) * residual := by
    -- Rewriting both sides with the common denominator `L^2` exposes the monotone division step.
    have hleft :
        (((γ : ℝ) * (L : ℝ) * residual) / (L : ℝ) ^ (2 : ℕ)) =
          ((γ : ℝ) / (L : ℝ)) * residual := by
      field_simp [pow_two, hL_ne]
    have hright :
        ((((L : ℝ) - (Lf : ℝ) / 2) * residual) / (L : ℝ) ^ (2 : ℕ)) =
          (((L : ℝ) - (Lf : ℝ) / 2) / (L : ℝ) ^ (2 : ℕ)) * residual := by
      rw [div_eq_mul_inv]
      ring
    rw [hleft, hright] at hdiv
    exact hdiv
  have hcoeff :
      ((((γ : ℝ) / (L : ℝ)) * residual : ℝ) : EReal) ≤
        ((((L : ℝ) - (Lf : ℝ) / 2) / (L : ℝ) ^ (2 : ℕ) * residual : ℝ) : EReal) := by
    exact EReal.coe_le_coe_iff.2 hcoeff_real
  apply (proximal_gradient_backtracking_accepts_iff f g γ L
    hg_effective_domain_subset_interior_f_effective_domain x).2
  exact le_trans hcoeff hdecrease

/-- The geometric curvature trials `s * η^i` eventually reach the smoothness threshold,
so some trial satisfies the B1 sufficient-decrease test under the smooth descent hypotheses. -/
theorem ProximalGradient.B1.exists_accepted_trial
    (hf_ne_bot : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hf_toReal_smooth_on_interior_effective_domain :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf) :
    ∃ i : ℕ,
      proximal_gradient_backtracking_accepts
        f g γ (proximal_gradient_backtracking_trial_stepsize s η i)
        hg_effective_domain_subset_interior_f_effective_domain x := by
  have hs_pos : 0 < (s : ℝ) := s.2
  have hη_gt_one : 1 < (η : ℝ) := η.2
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt
    (((Lf : ℝ) / (2 * (1 - (γ : ℝ)))) / (s : ℝ))
    hη_gt_one
  refine ⟨i, ?_⟩
  have hthreshold_lt :
      (Lf : ℝ) / (2 * (1 - (γ : ℝ))) <
        (proximal_gradient_backtracking_trial_stepsize s η i : ℝ) := by
    -- Geometric growth of `η^i` eventually pushes the trial stepsize above the threshold.
    rw [proximal_gradient_backtracking_trial_stepsize_coe]
    have hi' : (Lf : ℝ) / (2 * (1 - (γ : ℝ))) < (η : ℝ) ^ i * (s : ℝ) := by
      exact (div_lt_iff₀ hs_pos).1 hi
    simpa [mul_comm, mul_left_comm, mul_assoc] using hi'
  exact ProximalGradient.B1.accepts_of_threshold_le
    f g Lf
    hg_effective_domain_subset_interior_f_effective_domain
    γ x
    hf_ne_bot hf_effective_domain_convex
    hf_toReal_smooth_on_interior_effective_domain
    (proximal_gradient_backtracking_trial_stepsize s η i)
    hthreshold_lt.le

/-- Under the smooth descent hypotheses, a geometric trial rejected by the B1
sufficient-decrease test has curvature strictly below `Lf / (2 * (1 - γ))`. -/
theorem ProximalGradient.B1.trial_lt_threshold_of_rejected
    (hf_ne_bot : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hf_toReal_smooth_on_interior_effective_domain :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    {j : ℕ}
    (hreject :
      ¬ proximal_gradient_backtracking_accepts
        f g γ (proximal_gradient_backtracking_trial_stepsize s η j)
        hg_effective_domain_subset_interior_f_effective_domain x) :
    (proximal_gradient_backtracking_trial_stepsize s η j : ℝ) <
      (Lf : ℝ) / (2 * (1 - (γ : ℝ))) := by
  refine lt_of_not_ge fun hge ↦ ?_
  exact hreject <|
    ProximalGradient.B1.accepts_of_threshold_le
      f g Lf
      hg_effective_domain_subset_interior_f_effective_domain
      γ x
      hf_ne_bot hf_effective_domain_convex
      hf_toReal_smooth_on_interior_effective_domain
      (proximal_gradient_backtracking_trial_stepsize s η j)
      hge

/-- Under the smooth descent hypotheses at a point in the effective domain of `g`,
B1 has a valid index: its geometric trial is accepted and every earlier trial is rejected. -/
theorem ProximalGradient.B1.exists_index
    (hf_ne_bot : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hf_toReal_smooth_on_interior_effective_domain :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf) :
    ∃ i : ℕ,
      is_backtracking_procedure_B1_index
        f g s γ η
        hg_effective_domain_subset_interior_f_effective_domain x
        i := by
  classical
  have hex :
      ∃ i : ℕ,
        proximal_gradient_backtracking_accepts
          f g γ (proximal_gradient_backtracking_trial_stepsize s η i)
          hg_effective_domain_subset_interior_f_effective_domain x :=
    ProximalGradient.B1.exists_accepted_trial
      f g Lf hg_effective_domain_subset_interior_f_effective_domain
      s γ η x
      hf_ne_bot hf_effective_domain_convex
      hf_toReal_smooth_on_interior_effective_domain
  refine ⟨Nat.find hex, ?_⟩
  refine ⟨Nat.find_spec hex, ?_⟩
  intro j hj
  -- Every index smaller than the least accepted trial is rejected.
  intro hj_accepts
  exact Nat.not_lt_of_ge (Nat.find_min' hex hj_accepts) hj

/-- Under the smooth descent hypotheses, each valid B1 index gives an accepted curvature
at most `max s (η * Lf / (2 * (1 - γ)))`, where `s` is the initial curvature and `η`
is the geometric growth factor. -/
theorem ProximalGradient.B1.stepsize_le_max
    (hf_ne_bot : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hf_toReal_smooth_on_interior_effective_domain :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    {i : ℕ}
    (hi : is_backtracking_procedure_B1_index
      f g s γ η
      hg_effective_domain_subset_interior_f_effective_domain x
      i) :
    (proximal_gradient_backtracking_trial_stepsize s η i : ℝ) ≤
      max (s : ℝ)
        (((η : ℝ) * (Lf : ℝ)) /
          (2 * (1 - (γ : ℝ)))) := by
  cases i with
  | zero =>
      -- At the initial trial, the accepted stepsize is exactly `s`.
      simpa [proximal_gradient_backtracking_trial_stepsize_coe] using
        (le_max_left (s : ℝ)
          (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ)))))
  | succ n =>
      have hreject :
          ¬ proximal_gradient_backtracking_accepts
            f g γ (proximal_gradient_backtracking_trial_stepsize s η n)
            hg_effective_domain_subset_interior_f_effective_domain x :=
        is_backtracking_procedure_B1_index_minimal hi (Nat.lt_succ_self n)
      have htrial_lt_threshold :
          (proximal_gradient_backtracking_trial_stepsize s η n : ℝ) <
            (Lf : ℝ) / (2 * (1 - (γ : ℝ))) :=
        ProximalGradient.B1.trial_lt_threshold_of_rejected
          f g Lf hg_effective_domain_subset_interior_f_effective_domain
          s γ η x
          hf_ne_bot hf_effective_domain_convex
          hf_toReal_smooth_on_interior_effective_domain
          hreject
      have hη_pos : 0 < (η : ℝ) := lt_trans zero_lt_one η.2
      have hmul_lt :
          (η : ℝ) * (proximal_gradient_backtracking_trial_stepsize s η n : ℝ) <
            (η : ℝ) * ((Lf : ℝ) / (2 * (1 - (γ : ℝ)))) := by
        exact mul_lt_mul_of_pos_left htrial_lt_threshold hη_pos
      have hbound :
          (proximal_gradient_backtracking_trial_stepsize s η (n + 1) : ℝ) <
            (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ)))) := by
        -- The current accepted trial is `η` times its rejected predecessor.
        rw [ProximalGradient.Backtracking.trial_succ_coe]
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul_lt
      exact le_trans (le_of_lt hbound) (le_max_right (s : ℝ)
        (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ)))))

end

public section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

variable {f g : E → EReal} {Lf : NNReal}
variable [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
variable [Fact (is_convex_function g)]
variable
    (hf_ne_bot : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f))
    (hf_toReal_smooth_on_interior_effective_domain :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)

include hf_ne_bot hf_effective_domain_convex
  hg_effective_domain_subset_interior_f_effective_domain
  hf_toReal_smooth_on_interior_effective_domain

/-- When `f` never takes the value `⊥` and has convex effective domain,
and `f.toReal` is `Lf`-smooth on the interior containing the effective domain of `g`,
the decrease from a trajectory iterate to its proximal-gradient update at curvature `L k`
is bounded below by `((L k - Lf / 2) / (L k)^2) ‖G_{L k}(x^k)‖²`. -/
theorem ProximalGradient.sufficient_decrease_at_iterate
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L) (k : ℕ) :
    (f + g) ((proximal_gradient_trajectory_iterate htraj k : E)) -
        (f + g) (T[L k, f, g] (proximal_gradient_trajectory_iterate htraj k)) ≥
      (((((L k : ℝ) - (Lf : ℝ) / 2) / ((L k : ℝ) ^ (2 : ℕ))) *
          ‖G[L k, f, g] (proximal_gradient_trajectory_iterate htraj k)‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  simpa using
    prox_grad_sufficient_decrease
      f g Lf hf_ne_bot hf_effective_domain_convex
      hg_effective_domain_subset_interior_f_effective_domain
      hf_toReal_smooth_on_interior_effective_domain
      (L k) (proximal_gradient_trajectory_iterate htraj k)

/-- When `f` never takes the value `⊥` and has convex effective domain,
and `f.toReal` is `Lf`-smooth on the interior containing the effective domain of `g`,
a trajectory using B1 chooses curvature at most `max s (η * Lf / (2 * (1 - γ)))`
at every iterate. -/
theorem backtracking_B1_stepsize_le_max_at_iterate
    (s : PosReal) (γ : ProximalGradientBacktrackingDecreaseFraction)
    (η : ProximalGradientBacktrackingGrowthFactor)
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hbacktrack :
      uses_proximal_gradient_backtracking_B1_rule
        f g
        hg_effective_domain_subset_interior_f_effective_domain
        x L htraj s γ η)
    (k : ℕ) :
    (L k : ℝ) ≤ max (s : ℝ) (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ)))) := by
  rcases hbacktrack k with ⟨hxk, i, hi, hLk⟩
  let xkEff : effective_domain g :=
    ⟨(proximal_gradient_trajectory_iterate htraj k : E), hxk⟩
  have hbound :
      (proximal_gradient_backtracking_trial_stepsize s η i : ℝ) ≤
        max (s : ℝ) (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ)))) :=
    ProximalGradient.B1.stepsize_le_max
      f g Lf
      hg_effective_domain_subset_interior_f_effective_domain
      s γ η xkEff
      hf_ne_bot hf_effective_domain_convex
      hf_toReal_smooth_on_interior_effective_domain
      hi
  -- Rewrite the accepted trial stepsize back to the trajectory stepsize `L_k`.
  simpa [xkEff, hLk] using hbound

/-- When `f` never takes the value `⊥` and has convex effective domain,
and `f.toReal` is `Lf`-smooth on the interior containing the effective domain of `g`,
a trajectory with constant curvature `barL > Lf / 2` decreases the composite objective
at each step by at least `((barL - Lf / 2) / barL^2) ‖G_barL(x^k)‖²`. -/
theorem proximal_gradient_constant_stepsize_sufficient_decrease
    (barL : ProximalGradientConstantStepsizeParameter Lf) (x : ℕ → E)
    (htraj : is_proximal_gradient_trajectory f g x
      (Function.const ℕ barL))
    (k : ℕ) :
    (f + g) (x k) - (f + g) (x (k + 1)) ≥
      (((((barL : ℝ) - (Lf : ℝ) / 2) / ((barL : ℝ) ^ (2 : ℕ))) *
          ‖G[barL, f, g] (proximal_gradient_trajectory_iterate htraj k)‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  have hdescent :=
    ProximalGradient.sufficient_decrease_at_iterate
      hf_ne_bot hf_effective_domain_convex
      hg_effective_domain_subset_interior_f_effective_domain
      hf_toReal_smooth_on_interior_effective_domain htraj k
  simpa [proximal_gradient_trajectory_succ_eq_operator htraj k,
    proximal_gradient_trajectory_iterate] using hdescent

/-- When `f` never takes the value `⊥` and has convex effective domain,
and `f.toReal` is `Lf`-smooth on the interior containing the effective domain of `g`,
a trajectory using B1 decreases the composite objective at each step by at least
`(γ / max s (η * Lf / (2 * (1 - γ)))) ‖G_s(x^k)‖²`. -/
theorem proximal_gradient_backtracking_B1_sufficient_decrease
    (s : PosReal) (γ : ProximalGradientBacktrackingDecreaseFraction)
    (η : ProximalGradientBacktrackingGrowthFactor)
    (x : ℕ → E) (L : ℕ → PosReal)
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hbacktrack :
      uses_proximal_gradient_backtracking_B1_rule
        f g
        hg_effective_domain_subset_interior_f_effective_domain
        x L htraj s γ η)
    (k : ℕ) :
    (f + g) (x k) - (f + g) (x (k + 1)) ≥
      ((((γ : ℝ) / max (s : ℝ) (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ))))) *
          ‖G[s, f, g] (proximal_gradient_trajectory_iterate htraj k)‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  let xk := proximal_gradient_trajectory_iterate htraj k
  -- The accepted B1 index gives the sufficient-decrease inequality at the realized iterate.
  have haccept :
      ((((γ : ℝ) / (L k : ℝ)) * ‖G[L k, f, g] xk‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
        (f + g) (x k) - (f + g) (x (k + 1)) :=
    ProximalGradient.B1.accepted_decrease_at_iterate
      hg_effective_domain_subset_interior_f_effective_domain
      s γ η htraj hbacktrack k
  have hLk_le_max :
      (L k : ℝ) ≤ max (s : ℝ) (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ)))) := by
    exact backtracking_B1_stepsize_le_max_at_iterate
      hf_ne_bot hf_effective_domain_convex
      hg_effective_domain_subset_interior_f_effective_domain
      hf_toReal_smooth_on_interior_effective_domain
      s γ η htraj hbacktrack k
  have hs_le_Lk : (s : ℝ) ≤ (L k : ℝ) := by
    -- Every accepted trial has the form `s * η^i`, so it is at least the initial trial `s`.
    rcases hbacktrack k with ⟨_, i, _, hLk⟩
    rw [hLk, proximal_gradient_backtracking_trial_stepsize_coe]
    have hηge1 : (1 : ℝ) ≤ (η : ℝ) := le_of_lt η.2
    have hs_nonneg : 0 ≤ (s : ℝ) := le_of_lt s.2
    exact le_mul_of_one_le_right hs_nonneg (one_le_pow₀ hηge1)
  have hresidual_real :
      (((γ : ℝ) / max (s : ℝ) (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ)))) *
          ‖G[s, f, g] xk‖ ^ (2 : ℕ) : ℝ)) ≤
        (((γ : ℝ) / (L k : ℝ)) * ‖G[L k, f, g] xk‖ ^ (2 : ℕ) : ℝ) :=
    ProximalGradient.weighted_residual_sq_le_of_stepsize_bounds xk s (L k)
      _ (γ : ℝ) (le_of_lt γ.1.2) hs_le_Lk hLk_le_max
  have hresidual :
      ((((γ : ℝ) / max (s : ℝ) (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ)))) *
          ‖G[s, f, g] xk‖ ^ (2 : ℕ) : ℝ) : EReal)) ≤
        ((((γ : ℝ) / (L k : ℝ)) * ‖G[L k, f, g] xk‖ ^ (2 : ℕ) : ℝ) : EReal) := by
    exact_mod_cast hresidual_real
  -- Chain the coefficient/residual comparison with the accepted sufficient-decrease estimate.
  exact le_trans hresidual haccept

end

public section
section FundamentalProxGrad

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f g : E → EReal} [IsProperExtendedRealFunction g]
  [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]

/-- the prox-grad optimality condition gives the affine support
inequality for `g` at `xPlus = T_L(y)`. -/
lemma prox_grad_support_inequality
    (x : E) (y : interior (effective_domain f)) (L : PosReal) :
    let xPlus := T[L, f, g] y
    ((inner ℝ
        ((((L : ℝ) • ((y : E) - xPlus)) - ∇ (fun z ↦ (f z).toReal) (y : E)))
        (x - xPlus) : ℝ) : EReal) ≤
      g x - g xPlus := by
  let xPlus : E := T[L, f, g] y
  dsimp [xPlus]
  let z : E := (y : E) - (1 / L : ℝ) • ∇ (fun w ↦ (f w).toReal) (y : E)
  let hg_convex : is_convex_function g := Fact.out
  let hg_proper : IsProperExtendedRealFunction g := inferInstance
  have hprox : prox[((((1 / L : PosReal) : EReal) • g))] z = {xPlus} := by
    simpa [xPlus, z, proximal_gradient_step] using prox_grad_operator_eq_singleton f g L y
  rcases @scaled_prox_singleton_support_of_proper_convex
      E _ _ _ g (1 / L) inferInstance hg_convex z xPlus hprox with
    ⟨hxPlus_eff, hsupport⟩
  have hvector :
      ((1 / (1 / L : PosReal) : ℝ) • (z - xPlus)) =
        (((L : ℝ) • ((y : E) - xPlus)) - ∇ (fun w ↦ (f w).toReal) (y : E)) := by
    have hLinv : (1 / (1 / L : PosReal) : ℝ) = (L : ℝ) := by
      simp
    have hz_sub :
        z - xPlus = ((y : E) - xPlus) - (1 / L : ℝ) • ∇ (fun w ↦ (f w).toReal) (y : E) := by
      dsimp [z]
      abel
    have hcancel : (L : ℝ) * (1 / L : ℝ) = 1 := by
      field_simp [show (L : ℝ) ≠ 0 by exact (PosReal.coe_pos L).ne']
    rw [hLinv, hz_sub, smul_sub, smul_smul, hcancel, one_smul]
  by_cases hxg : x ∈ effective_domain g
  · have hsupport' := hsupport x hxg
    rwa [hvector] at hsupport'
  · have hgx_top : g x = ⊤ := by
      rw [mem_effective_domain] at hxg
      exact le_antisymm le_top (not_lt.mp hxg)
    have hxPlus_val :
        g xPlus = (((g xPlus).toReal : ℝ) : EReal) := by
      exact (EReal.coe_toReal (mem_effective_domain.mp hxPlus_eff).ne (hg_proper.ne_bot _)).symm
    rw [hgx_top, hxPlus_val, EReal.top_sub_coe]
    exact le_top

/-- the base-step inner product equals the standard half-difference of
squared norms. -/
lemma inner_base_step_eq_half_norm_balance
    (x : E) (y : interior (effective_domain f)) (L : PosReal) :
    let xPlus := T[L, f, g] y
    inner ℝ ((y : E) - xPlus) (x - xPlus) =
      (‖xPlus - (y : E)‖ ^ (2 : ℕ) + ‖x - xPlus‖ ^ (2 : ℕ) -
        ‖x - (y : E)‖ ^ (2 : ℕ)) / 2 := by
  let xPlus : E := T[L, f, g] y
  have hsq :
      ‖x - (y : E)‖ ^ (2 : ℕ) =
        ‖x - xPlus‖ ^ (2 : ℕ) -
          2 * inner ℝ (x - xPlus) ((y : E) - xPlus) +
            ‖(y : E) - xPlus‖ ^ (2 : ℕ) := by
    simpa [xPlus, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      (norm_sub_sq_real (x - xPlus) ((y : E) - xPlus))
  have hcomm :
      inner ℝ ((y : E) - xPlus) (x - xPlus) =
        inner ℝ (x - xPlus) ((y : E) - xPlus) := by
    rw [real_inner_comm]
  have hnorm :
      ‖(y : E) - xPlus‖ ^ (2 : ℕ) = ‖xPlus - (y : E)‖ ^ (2 : ℕ) := by
    simp [norm_sub_rev]
  nlinarith [hsq, hcomm, hnorm]

/-- the affine support inequality for `g` rewrites into the exact
quadratic prox-gap expression used in the final estimate. -/
lemma prox_grad_g_gap_lower_bound
    (x : E) (y : interior (effective_domain f)) (L : PosReal) :
    let xPlus := T[L, f, g] y
    ((((L : ℝ) / 2) * ‖x - xPlus‖ ^ (2 : ℕ) -
        ((L : ℝ) / 2) * ‖x - (y : E)‖ ^ (2 : ℕ) +
        (((L : ℝ) / 2) * ‖xPlus - (y : E)‖ ^ (2 : ℕ) -
          inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (x - xPlus) : ℝ)) : EReal) +
      g xPlus ≤ g x := by
  let xPlus : E := T[L, f, g] y
  dsimp [xPlus]
  let grad : E := ∇ (fun z ↦ (f z).toReal) (y : E)
  let gapR : ℝ :=
    ((L : ℝ) / 2) * ‖x - xPlus‖ ^ (2 : ℕ) -
      ((L : ℝ) / 2) * ‖x - (y : E)‖ ^ (2 : ℕ) +
      (((L : ℝ) / 2) * ‖xPlus - (y : E)‖ ^ (2 : ℕ) -
        inner ℝ grad (x - xPlus))
  have hsupport := @prox_grad_support_inequality E _ _ _ f g _ _ _ x y L
  have hsupport' :
      (((gapR : ℝ)) : EReal) ≤ g x - g xPlus := by
    have hsupportx :
        ((inner ℝ (((L : ℝ) • ((y : E) - xPlus)) - grad) (x - xPlus) : ℝ) : EReal) ≤
          g x - g xPlus := by
      simpa [xPlus, grad] using hsupport
    have hleft_eq :
        inner ℝ (((L : ℝ) • ((y : E) - xPlus)) - grad) (x - xPlus) = gapR := by
      have hsmul :
          inner ℝ ((L : ℝ) • ((y : E) - xPlus)) (x - xPlus) =
            (L : ℝ) * inner ℝ ((y : E) - xPlus) (x - xPlus) := by
        rw [inner_smul_left]
        simp
      calc
        inner ℝ (((L : ℝ) • ((y : E) - xPlus)) - grad) (x - xPlus) =
            inner ℝ ((L : ℝ) • ((y : E) - xPlus)) (x - xPlus) -
              inner ℝ grad (x - xPlus) := by
              rw [inner_sub_left]
        _ = (L : ℝ) * inner ℝ ((y : E) - xPlus) (x - xPlus) -
              inner ℝ grad (x - xPlus) := by
              rw [hsmul]
        _ = (L : ℝ) *
              ((‖xPlus - (y : E)‖ ^ (2 : ℕ) + ‖x - xPlus‖ ^ (2 : ℕ) -
                  ‖x - (y : E)‖ ^ (2 : ℕ)) / 2) -
              inner ℝ grad (x - xPlus) := by
              rw [inner_base_step_eq_half_norm_balance x y L]
        _ = gapR := by
              dsimp [gapR]
              ring
    have hleft_eqE :
        (((gapR : ℝ)) : EReal) =
          ((inner ℝ (((L : ℝ) • ((y : E) - xPlus)) - grad) (x - xPlus) : ℝ) : EReal) := by
      exact congrArg (fun t : ℝ ↦ ((t : ℝ) : EReal)) hleft_eq.symm
    rw [hleft_eqE]
    exact hsupportx
  exact EReal.add_le_of_le_sub hsupport'

/-- if the accepted upper model is based at a point where `f(y) = ⊥`,
then the accepted prox-gradient step also has `f(T_L(y)) = ⊥`. -/
lemma accepted_model_forces_step_bot_of_base_bot
    (y : interior (effective_domain f)) (L : PosReal)
    (hmodel : proximal_gradient_backtracking_B2_accepts f g L y)
    (hfy_bot : f (y : E) = ⊥) :
    let xPlus := T[L, f, g] y
    f xPlus = ⊥ := by
  let xPlus : E := T[L, f, g] y
  dsimp [xPlus]
  have hmodel' :
      f xPlus ≤
        f (y : E) +
          ((inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (xPlus - (y : E)) +
            ((L : ℝ) / 2) * ‖xPlus - (y : E)‖ ^ (2 : ℕ) : ℝ) : EReal) := by
    simpa [xPlus] using
      (proximal_gradient_backtracking_B2_accepts_iff f g L y).1 hmodel
  have hle_bot : f xPlus ≤ ⊥ := by
    simpa [hfy_bot] using hmodel'
  exact le_antisymm hle_bot bot_le

/-- if the accepted upper model is based at a point where `f(y)` is
finite, then the accepted prox-gradient step cannot satisfy `f(T_L(y)) = ⊤`. -/
lemma accepted_model_forces_step_ne_top_of_base_finite
    (y : interior (effective_domain f)) (L : PosReal)
    (hmodel : proximal_gradient_backtracking_B2_accepts f g L y)
    (hfy_bot : f (y : E) ≠ ⊥) :
    let xPlus := T[L, f, g] y
    f xPlus ≠ ⊤ := by
  let xPlus : E := T[L, f, g] y
  dsimp [xPlus]
  have hfy_top : f (y : E) ≠ ⊤ := (mem_effective_domain.mp (interior_subset y.2)).ne
  have hmodel' :
      f xPlus ≤
        f (y : E) +
          ((inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (xPlus - (y : E)) +
            ((L : ℝ) / 2) * ‖xPlus - (y : E)‖ ^ (2 : ℕ) : ℝ) : EReal) := by
    simpa [xPlus] using
      (proximal_gradient_backtracking_B2_accepts_iff f g L y).1 hmodel
  have hfy_val :
      f (y : E) = (((f (y : E)).toReal : ℝ) : EReal) := by
    exact (EReal.coe_toReal hfy_top hfy_bot).symm
  have hfinite_rhs :
      f (y : E) +
        ((inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (xPlus - (y : E)) +
          ((L : ℝ) / 2) * ‖xPlus - (y : E)‖ ^ (2 : ℕ) : ℝ) : EReal) =
        (((f (y : E)).toReal +
            (inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (xPlus - (y : E)) +
              ((L : ℝ) / 2) * ‖xPlus - (y : E)‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
    rw [hfy_val]
    exact
      (EReal.coe_add
        (f (y : E)).toReal
        (inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (xPlus - (y : E)) +
          ((L : ℝ) / 2) * ‖xPlus - (y : E)‖ ^ (2 : ℕ))).symm
  -- The accepted upper-model right-hand side is finite, so `f(xPlus) = ⊤` is impossible.
  intro hfxPlus_top
  rw [hfxPlus_top, hfinite_rhs] at hmodel'
  have htopgt :
      (⊤ : EReal) >
        (((f (y : E)).toReal +
            (inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (xPlus - (y : E)) +
              ((L : ℝ) / 2) * ‖xPlus - (y : E)‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
    simpa using
      (lt_top_iff_ne_top.mpr
        (EReal.coe_ne_top
          ((f (y : E)).toReal +
            (inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (xPlus - (y : E)) +
              ((L : ℝ) / 2) * ‖xPlus - (y : E)‖ ^ (2 : ℕ)))))
  have hnot :
      ¬ (⊤ : EReal) ≤
        (((f (y : E)).toReal +
            (inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (xPlus - (y : E)) +
              ((L : ℝ) / 2) * ‖xPlus - (y : E)‖ ^ (2 : ℕ)) : ℝ) : EReal) :=
    not_le_of_gt htopgt
  exact hnot hmodel'

omit [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)] in
/-- on the finite branch, the model right-hand side
`g(x) + f(y) + ⟪∇f(y), x - y⟫` is exactly `F(x) - ℓ_f(x, y)`. -/
lemma objective_minus_linearization_eq_model_rhs_of_finite_values
    (x : E) (y : interior (effective_domain f))
    (hxg : x ∈ effective_domain g)
    (hfx_bot : f x ≠ ⊥) (hfx_top : f x ≠ ⊤)
    (hfy_bot : f (y : E) ≠ ⊥) :
    g x + f (y : E) +
        (inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (x - (y : E)) : EReal) =
      (f + g) x - ℓ[f, x, y] := by
  let hg_proper : IsProperExtendedRealFunction g := inferInstance
  have hfy_top : f (y : E) ≠ ⊤ := (mem_effective_domain.mp (interior_subset y.2)).ne
  have hgx_val :
      g x = (((g x).toReal : ℝ) : EReal) := by
    exact (EReal.coe_toReal (mem_effective_domain.mp hxg).ne (hg_proper.ne_bot _)).symm
  have hfx_val :
      f x = (((f x).toReal : ℝ) : EReal) := by
    exact (EReal.coe_toReal hfx_top hfx_bot).symm
  have hfy_val :
      f (y : E) = (((f (y : E)).toReal : ℝ) : EReal) := by
    exact (EReal.coe_toReal hfy_top hfy_bot).symm
  have hFx :
      (f + g) x = ((((f x).toReal + (g x).toReal : ℝ)) : EReal) := by
    -- The composite objective at `x` is the sum of two finite real values.
    rw [Pi.add_apply f g _, hfx_val, hgx_val]
    exact (EReal.coe_add (f x).toReal (g x).toReal).symm
  have hℓ :
      ℓ[f, x, y] =
        (((f x).toReal - (f (y : E)).toReal -
            inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (x - (y : E)) : ℝ) : EReal) := by
    -- Unfold the linearization defect and rewrite the surviving `EReal` terms as coercions.
    rw [prox_gradient_linearization_defect_eq, hfx_val, hfy_val, EReal.coe_sub]
    exact
      (EReal.coe_sub
        ((f x).toReal - (f (y : E)).toReal)
        (inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (x - (y : E)))).symm
  have hleft :
      g x + f (y : E) +
          (inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (x - (y : E)) : EReal) =
        (((g x).toReal + (f (y : E)).toReal +
            inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (x - (y : E)) : ℝ) : EReal) := by
    -- The model right-hand side is also a finite real value on this branch.
    rw [hgx_val, hfy_val, ← EReal.coe_add]
    exact
      (EReal.coe_add
        ((g x).toReal + (f (y : E)).toReal)
        (inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (x - (y : E)))).symm
  rw [hleft, hFx, hℓ, EReal.coe_sub]
  congr 1
  ring

/-- on the surviving finite branch, the prox-support inequality and
the accepted model inequality combine into one pure real objective-gap estimate. -/
lemma prox_grad_finite_branch_real_gap
    (x : E) (y : interior (effective_domain f)) (L : PosReal)
    (hmodel : proximal_gradient_backtracking_B2_accepts f g L y)
    (hfx_bot : f x ≠ ⊥) (hfy_bot : f (y : E) ≠ ⊥)
    (hxPlus_bot : let xPlus := T[L, f, g] y; f xPlus ≠ ⊥)
    (hFx_top : (f + g) x ≠ ⊤) :
    let xPlus := T[L, f, g] y
    ((((L : ℝ) / 2) * ‖x - xPlus‖ ^ (2 : ℕ) -
        ((L : ℝ) / 2) * ‖x - (y : E)‖ ^ (2 : ℕ)) +
        ((f x).toReal - (f (y : E)).toReal -
          inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (x - (y : E)))) ≤
      ((f x).toReal + (g x).toReal) - ((f xPlus).toReal + (g xPlus).toReal) := by
  let xPlus : E := T[L, f, g] y
  dsimp [xPlus] at hxPlus_bot ⊢
  let hg_proper : IsProperExtendedRealFunction g := inferInstance
  let grad : E := ∇ (fun z ↦ (f z).toReal) (y : E)
  let quadR : ℝ :=
    ((L : ℝ) / 2) * ‖x - xPlus‖ ^ (2 : ℕ) -
      ((L : ℝ) / 2) * ‖x - (y : E)‖ ^ (2 : ℕ)
  let tailR : ℝ :=
    ((L : ℝ) / 2) * ‖xPlus - (y : E)‖ ^ (2 : ℕ) -
      inner ℝ grad (x - xPlus)
  have hfy_top : f (y : E) ≠ ⊤ := (mem_effective_domain.mp (interior_subset y.2)).ne
  -- The finite-branch hypothesis `(f + g) x ≠ ⊤` forces `x ∈ dom(g)`.
  have hxg : x ∈ effective_domain g := by
    by_contra hxg
    have hgx_top : g x = ⊤ := by
      rw [mem_effective_domain] at hxg
      exact le_antisymm le_top (not_lt.mp hxg)
    have hFx_eq_top : (f + g) x = ⊤ := by
      rw [Pi.add_apply f g _, hgx_top]
      exact EReal.add_top_of_ne_bot hfx_bot
    exact hFx_top hFx_eq_top
  have hgx_bot : g x ≠ ⊥ := hg_proper.ne_bot _
  -- The same branch exclusion then rules out `f x = ⊤`.
  have hfx_top : f x ≠ ⊤ := by
    intro hfx_top
    have hFx_eq_top : (f + g) x = ⊤ := by
      rw [Pi.add_apply f g _, hfx_top, add_comm]
      exact EReal.add_top_of_ne_bot hgx_bot
    exact hFx_top hFx_eq_top
  have hxPlusg :
      xPlus ∈ effective_domain g :=
    prox_grad_operator_mem_effective_domain_g f g L y
  have hxPlus_top :
      f xPlus ≠ ⊤ :=
    accepted_model_forces_step_ne_top_of_base_finite y L hmodel hfy_bot
  have hgx_val :
      g x = (((g x).toReal : ℝ) : EReal) := by
    exact (EReal.coe_toReal (mem_effective_domain.mp hxg).ne hgx_bot).symm
  have hgxPlus_val :
      g xPlus = (((g xPlus).toReal : ℝ) : EReal) := by
    exact (EReal.coe_toReal (mem_effective_domain.mp hxPlusg).ne (hg_proper.ne_bot _)).symm
  have hfxPlus_val :
      f xPlus = (((f xPlus).toReal : ℝ) : EReal) := by
    exact (EReal.coe_toReal hxPlus_top hxPlus_bot).symm
  have hfy_val :
      f (y : E) = (((f (y : E)).toReal : ℝ) : EReal) := by
    exact (EReal.coe_toReal hfy_top hfy_bot).symm
  have hgap_real :
      quadR + tailR ≤ (g x).toReal - (g xPlus).toReal := by
    have hgapE :
        (((quadR + tailR : ℝ)) : EReal) + g xPlus ≤ g x := by
      simpa [xPlus, grad, quadR, tailR] using!
        prox_grad_g_gap_lower_bound x y L
    have hgapE' :
        (((quadR + tailR : ℝ)) : EReal) ≤ g x - g xPlus := by
      have hgapIff :
          (((quadR + tailR : ℝ)) : EReal) ≤ g x - g xPlus ↔
            (((quadR + tailR : ℝ)) : EReal) + g xPlus ≤ g x :=
        EReal.le_sub_iff_add_le
          (Or.inr hgx_bot)
          (Or.inl (mem_effective_domain.mp hxPlusg).ne)
      exact hgapIff.2 hgapE
    rw [hgx_val, hgxPlus_val] at hgapE'
    have hgapE'' :
        (((quadR + tailR : ℝ)) : EReal) ≤
          ((((g x).toReal - (g xPlus).toReal : ℝ)) : EReal) := by
      simpa [EReal.coe_sub] using hgapE'
    exact EReal.coe_le_coe_iff.mp hgapE''
  have hmodel_real :
      (f xPlus).toReal ≤
        (f (y : E)).toReal +
          (inner ℝ grad (xPlus - (y : E)) +
            ((L : ℝ) / 2) * ‖xPlus - (y : E)‖ ^ (2 : ℕ)) := by
    have hmodelE :
        f xPlus ≤
          f (y : E) +
            ((inner ℝ grad (xPlus - (y : E)) +
              ((L : ℝ) / 2) * ‖xPlus - (y : E)‖ ^ (2 : ℕ) : ℝ) : EReal) := by
      simpa [xPlus, grad] using
        (proximal_gradient_backtracking_B2_accepts_iff f g L y).1 hmodel
    rw [hfxPlus_val, hfy_val] at hmodelE
    have hmodelE' :
        (((f xPlus).toReal : ℝ) : EReal) ≤
          ((((f (y : E)).toReal +
              (inner ℝ grad (xPlus - (y : E)) +
                ((L : ℝ) / 2) * ‖xPlus - (y : E)‖ ^ (2 : ℕ)) : ℝ)) : EReal) := by
      simpa [EReal.coe_add, add_assoc, add_left_comm, add_comm] using hmodelE
    exact EReal.coe_le_coe_iff.mp hmodelE'
  -- Splitting `⟪∇f(y), x - y⟫` along `x - y = (x - xPlus) + (xPlus - y)` matches the decomposition used in the estimate.
  have hinner_split :
      inner ℝ grad (x - (y : E)) =
        inner ℝ grad (x - xPlus) + inner ℝ grad (xPlus - (y : E)) := by
    have hdecomp : x - (y : E) = (x - xPlus) + (xPlus - (y : E)) := by
      abel
    calc
      inner ℝ grad (x - (y : E)) = inner ℝ grad ((x - xPlus) + (xPlus - (y : E))) := by
        rw [hdecomp]
      _ = inner ℝ grad (x - xPlus) + inner ℝ grad (xPlus - (y : E)) := by
        rw [inner_add_right]
  -- The two real inequalities are exactly the textbook `φ(x) - F(xPlus)` comparison.
  dsimp [quadR, tailR] at hgap_real ⊢
  linarith

/-- on the surviving finite branch, rewrite the final `EReal` goal into
the exact pure real objective-gap inequality. -/
lemma fundamental_prox_grad_goal_normal_form
    (x : E) (y : interior (effective_domain f)) (L : PosReal)
    (hxg : x ∈ effective_domain g)
    (hxPlusg : let xPlus := T[L, f, g] y; xPlus ∈ effective_domain g)
    (hfx_bot : f x ≠ ⊥) (hfx_top : f x ≠ ⊤)
    (hfy_bot : f (y : E) ≠ ⊥)
    (hxPlus_bot : let xPlus := T[L, f, g] y; f xPlus ≠ ⊥)
    (hxPlus_top : let xPlus := T[L, f, g] y; f xPlus ≠ ⊤) :
    let xPlus := T[L, f, g] y
    ((f + g) x - (f + g) xPlus ≥
      ((((L : ℝ) / 2) * ‖x - xPlus‖ ^ (2 : ℕ) -
          ((L : ℝ) / 2) * ‖x - (y : E)‖ ^ (2 : ℕ) : ℝ) : EReal) +
        ℓ[f, x, y]) ↔
      ((((L : ℝ) / 2) * ‖x - xPlus‖ ^ (2 : ℕ) -
          ((L : ℝ) / 2) * ‖x - (y : E)‖ ^ (2 : ℕ)) +
          ((f x).toReal - (f (y : E)).toReal -
            inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (x - (y : E)))) ≤
        ((f x).toReal + (g x).toReal) - ((f xPlus).toReal + (g xPlus).toReal) := by
  let xPlus : E := T[L, f, g] y
  have hxPlusg' : xPlus ∈ effective_domain g := by
    simpa [xPlus] using hxPlusg
  have hxPlus_bot' : f xPlus ≠ ⊥ := by
    simpa [xPlus] using hxPlus_bot
  have hxPlus_top' : f xPlus ≠ ⊤ := by
    simpa [xPlus] using hxPlus_top
  let hg_proper : IsProperExtendedRealFunction g := inferInstance
  let quadR : ℝ :=
    ((L : ℝ) / 2) * ‖x - xPlus‖ ^ (2 : ℕ) -
      ((L : ℝ) / 2) * ‖x - (y : E)‖ ^ (2 : ℕ)
  let ellR : ℝ :=
    (f x).toReal - (f (y : E)).toReal -
      inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (x - (y : E))
  have hfy_top : f (y : E) ≠ ⊤ := (mem_effective_domain.mp (interior_subset y.2)).ne
  have hgx_val :
      g x = (((g x).toReal : ℝ) : EReal) := by
    exact (EReal.coe_toReal (mem_effective_domain.mp hxg).ne (hg_proper.ne_bot _)).symm
  have hgxPlus_val :
      g xPlus = (((g xPlus).toReal : ℝ) : EReal) := by
    exact (EReal.coe_toReal (mem_effective_domain.mp hxPlusg').ne (hg_proper.ne_bot _)).symm
  have hfx_val :
      f x = (((f x).toReal : ℝ) : EReal) := by
    exact (EReal.coe_toReal hfx_top hfx_bot).symm
  have hfxPlus_val :
      f xPlus = (((f xPlus).toReal : ℝ) : EReal) := by
    exact (EReal.coe_toReal hxPlus_top' hxPlus_bot').symm
  have hFy_val :
      f (y : E) = (((f (y : E)).toReal : ℝ) : EReal) := by
    exact (EReal.coe_toReal hfy_top hfy_bot).symm
  have hFx :
      (f + g) x = ((((f x).toReal + (g x).toReal : ℝ)) : EReal) := by
    -- Both objective terms at `x` are finite on the surviving branch.
    rw [Pi.add_apply f g _, hfx_val, hgx_val]
    exact (EReal.coe_add (f x).toReal (g x).toReal).symm
  have hFxPlus :
      (f + g) xPlus = ((((f xPlus).toReal + (g xPlus).toReal : ℝ)) : EReal) := by
    -- The realized prox-gradient step is also finite for both summands.
    rw [Pi.add_apply f g _, hfxPlus_val, hgxPlus_val]
    exact (EReal.coe_add (f xPlus).toReal (g xPlus).toReal).symm
  have hFgap :
      (f + g) x - (f + g) xPlus =
        ((((f x).toReal + (g x).toReal) -
            ((f xPlus).toReal + (g xPlus).toReal) : ℝ) : EReal) := by
    rw [hFx, hFxPlus, EReal.coe_sub]
  have hℓ :
      ℓ[f, x, y] = ((ellR : ℝ) : EReal) := by
    -- Unfold the linearization defect once, then rewrite it as a single real coercion.
    rw [prox_gradient_linearization_defect_eq, hfx_val, hFy_val, EReal.coe_sub]
    exact
      (EReal.coe_sub
        ((f x).toReal - (f (y : E)).toReal)
        (inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (x - (y : E)))).symm
  simpa [xPlus] using
    (show
      ((f + g) x - (f + g) xPlus ≥
        ((((L : ℝ) / 2) * ‖x - xPlus‖ ^ (2 : ℕ) -
            ((L : ℝ) / 2) * ‖x - (y : E)‖ ^ (2 : ℕ) : ℝ) : EReal) +
          ℓ[f, x, y]) ↔
        ((((L : ℝ) / 2) * ‖x - xPlus‖ ^ (2 : ℕ) -
            ((L : ℝ) / 2) * ‖x - (y : E)‖ ^ (2 : ℕ)) +
            ((f x).toReal - (f (y : E)).toReal -
              inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (x - (y : E)))) ≤
          ((f x).toReal + (g x).toReal) - ((f xPlus).toReal + (g xPlus).toReal) from by
      constructor
      · intro hgoal
        rw [hFgap, hℓ] at hgoal
        have hgoal' :
            (((quadR + ellR : ℝ)) : EReal) ≤
              ((((f x).toReal + (g x).toReal) -
                  ((f xPlus).toReal + (g xPlus).toReal) : ℝ) : EReal) := by
          simpa [quadR, ellR, EReal.coe_add, add_assoc, add_left_comm, add_comm] using hgoal
        exact EReal.coe_le_coe_iff.mp hgoal'
      · intro hgoal
        have hgoal' :
            (((quadR + ellR : ℝ)) : EReal) ≤
              ((((f x).toReal + (g x).toReal) -
                  ((f xPlus).toReal + (g xPlus).toReal) : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr hgoal
        rw [hFgap, hℓ]
        simpa [quadR, ellR, EReal.coe_add, add_assoc, add_left_comm, add_comm] using hgoal')

/-- once the `⊥`/`⊤` branches are excluded, the proved prox-support
gap and the accepted upper-model inequality combine to give the final textbook estimate. -/
lemma fundamental_prox_grad_inequality_finite_branch
    (x : E) (y : interior (effective_domain f)) (L : PosReal)
    (hmodel : proximal_gradient_backtracking_B2_accepts f g L y)
    (hfx_bot : f x ≠ ⊥) (hfy_bot : f (y : E) ≠ ⊥)
    (hxPlus_bot : let xPlus := T[L, f, g] y; f xPlus ≠ ⊥)
    (hFx_top : (f + g) x ≠ ⊤) :
    let xPlus := T[L, f, g] y
    (f + g) x - (f + g) xPlus ≥
      ((((L : ℝ) / 2) * ‖x - xPlus‖ ^ (2 : ℕ) -
          ((L : ℝ) / 2) * ‖x - (y : E)‖ ^ (2 : ℕ) : ℝ) : EReal) +
        ℓ[f, x, y] := by
  let xPlus : E := T[L, f, g] y
  have hxPlus_bot' : f xPlus ≠ ⊥ := by
    simpa [xPlus] using hxPlus_bot
  let hg_proper : IsProperExtendedRealFunction g := inferInstance
  -- The finite-objective branch implies `x ∈ dom(g)`, hence both summands at `x` are finite.
  have hxg : x ∈ effective_domain g := by
    by_contra hxg
    have hgx_top : g x = ⊤ := by
      rw [mem_effective_domain] at hxg
      exact le_antisymm le_top (not_lt.mp hxg)
    have hFx_eq_top : (f + g) x = ⊤ := by
      rw [Pi.add_apply f g _, hgx_top]
      exact EReal.add_top_of_ne_bot hfx_bot
    exact hFx_top hFx_eq_top
  have hfx_top : f x ≠ ⊤ := by
    intro hfx_top
    have hFx_eq_top : (f + g) x = ⊤ := by
      rw [Pi.add_apply f g _, hfx_top, add_comm]
      exact EReal.add_top_of_ne_bot (hg_proper.ne_bot _)
    exact hFx_top hFx_eq_top
  have hxPlusg :
      xPlus ∈ effective_domain g :=
    prox_grad_operator_mem_effective_domain_g f g L y
  have hxPlus_top :
      f xPlus ≠ ⊤ :=
    accepted_model_forces_step_ne_top_of_base_finite y L hmodel hfy_bot
  -- Route correction: normalize the goal once, then close it with the pure real gap lemma.
  have hnorm :
      ((f + g) x - (f + g) xPlus ≥
        ((((L : ℝ) / 2) * ‖x - xPlus‖ ^ (2 : ℕ) -
            ((L : ℝ) / 2) * ‖x - (y : E)‖ ^ (2 : ℕ) : ℝ) : EReal) +
          ℓ[f, x, y]) ↔
        ((((L : ℝ) / 2) * ‖x - xPlus‖ ^ (2 : ℕ) -
            ((L : ℝ) / 2) * ‖x - (y : E)‖ ^ (2 : ℕ)) +
            ((f x).toReal - (f (y : E)).toReal -
              inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (x - (y : E)))) ≤
          ((f x).toReal + (g x).toReal) - ((f xPlus).toReal + (g xPlus).toReal) := by
    simpa [xPlus] using
      (fundamental_prox_grad_goal_normal_form
        x y L
        hxg
        (by simpa [xPlus] using hxPlusg)
        hfx_bot hfx_top hfy_bot
        (by simpa [xPlus] using hxPlus_bot')
        (by simpa [xPlus] using hxPlus_top))
  have hreal :
      ((((L : ℝ) / 2) * ‖x - xPlus‖ ^ (2 : ℕ) -
          ((L : ℝ) / 2) * ‖x - (y : E)‖ ^ (2 : ℕ)) +
          ((f x).toReal - (f (y : E)).toReal -
            inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (x - (y : E)))) ≤
        ((f x).toReal + (g x).toReal) - ((f xPlus).toReal + (g xPlus).toReal) := by
    simpa [xPlus] using
      (prox_grad_finite_branch_real_gap
        x y L hmodel hfx_bot hfy_bot
        (by simpa [xPlus] using hxPlus_bot') hFx_top)
  have hgoal :
      (f + g) x - (f + g) xPlus ≥
        ((((L : ℝ) / 2) * ‖x - xPlus‖ ^ (2 : ℕ) -
            ((L : ℝ) / 2) * ‖x - (y : E)‖ ^ (2 : ℕ) : ℝ) : EReal) +
          ℓ[f, x, y] :=
    hnorm.mpr hreal
  simpa [xPlus] using hgoal

/-- Under the accepted B2 upper-model inequality at `y`, the composite objective satisfies
`F(x) - F(xPlus) ≥ (L / 2) ‖x - xPlus‖² - (L / 2) ‖x - y‖² + ℓ_f(x, y)`,
with `xPlus = T_L(y)`, including the extended-real boundary cases. -/
theorem fundamental_prox_grad_inequality
    (x : E) (y : interior (effective_domain f)) (L : PosReal)
    (hmodel : proximal_gradient_backtracking_B2_accepts f g L y) :
    let xPlus := T[L, f, g] y
    (f + g) x - (f + g) xPlus ≥
      ((((L : ℝ) / 2) * ‖x - xPlus‖ ^ (2 : ℕ) -
          ((L : ℝ) / 2) * ‖x - (y : E)‖ ^ (2 : ℕ) : ℝ) : EReal) +
        ℓ[f, x, y] := by
  let xPlus : E := T[L, f, g] y
  let hg_proper : IsProperExtendedRealFunction g := inferInstance
  by_cases hfx_bot_eq : f x = ⊥
  · -- If `f x = ⊥`, then the linearization defect is already `⊥`, so the claim is immediate.
    have hgoal :
        (f + g) x - (f + g) xPlus ≥
          ((((L : ℝ) / 2) * ‖x - xPlus‖ ^ (2 : ℕ) -
              ((L : ℝ) / 2) * ‖x - (y : E)‖ ^ (2 : ℕ) : ℝ) : EReal) +
            ℓ[f, x, y] := by
      have hℓ_bot : ℓ[f, x, y] = ⊥ := by
        rw [prox_gradient_linearization_defect_eq, hfx_bot_eq]
        simp only [EReal.bot_sub]
      rw [hℓ_bot]
      simp only [EReal.add_bot, bot_le]
    simpa [xPlus] using hgoal
  · have hfx_bot : f x ≠ ⊥ := hfx_bot_eq
    have hFx_ne_bot : (f + g) x ≠ ⊥ := by
      rw [Pi.add_apply f g _]
      exact (EReal.add_ne_bot_iff.mpr ⟨hfx_bot, hg_proper.ne_bot _⟩)
    by_cases hfy_bot_eq : f (y : E) = ⊥
    · -- If `f y = ⊥`, acceptance forces the prox-gradient step to have `f xPlus = ⊥`.
      have hxPlus_bot_eq :
          f xPlus = ⊥ :=
        by simpa [xPlus] using
          (accepted_model_forces_step_bot_of_base_bot y L hmodel hfy_bot_eq)
      have hgoal :
          (f + g) x - (f + g) xPlus ≥
            ((((L : ℝ) / 2) * ‖x - xPlus‖ ^ (2 : ℕ) -
                ((L : ℝ) / 2) * ‖x - (y : E)‖ ^ (2 : ℕ) : ℝ) : EReal) +
              ℓ[f, x, y] := by
        have hFxPlus_bot : (f + g) xPlus = ⊥ := by
          rw [Pi.add_apply f g _, hxPlus_bot_eq]
          simp only [EReal.bot_add]
        rw [hFxPlus_bot, EReal.sub_bot hFx_ne_bot]
        exact le_top
      simpa [xPlus] using hgoal
    · have hfy_bot : f (y : E) ≠ ⊥ := hfy_bot_eq
      by_cases hxPlus_bot_eq : f xPlus = ⊥
      · -- If the step value is `⊥`, the left-hand side is again `⊤`.
        have hgoal :
            (f + g) x - (f + g) xPlus ≥
              ((((L : ℝ) / 2) * ‖x - xPlus‖ ^ (2 : ℕ) -
                  ((L : ℝ) / 2) * ‖x - (y : E)‖ ^ (2 : ℕ) : ℝ) : EReal) +
                ℓ[f, x, y] := by
          have hFxPlus_bot : (f + g) xPlus = ⊥ := by
            rw [Pi.add_apply f g _, hxPlus_bot_eq]
            simp only [EReal.bot_add]
          rw [hFxPlus_bot, EReal.sub_bot hFx_ne_bot]
          exact le_top
        simpa [xPlus] using hgoal
      · have hxPlus_bot : f xPlus ≠ ⊥ := hxPlus_bot_eq
        by_cases hFx_top_eq : (f + g) x = ⊤
        · -- If `(f + g) x = ⊤`, rewrite the finite step value as a real coercion and finish.
          have hxPlusg :
              xPlus ∈ effective_domain g :=
            prox_grad_operator_mem_effective_domain_g f g L y
          have hxPlus_top :
              f xPlus ≠ ⊤ :=
            accepted_model_forces_step_ne_top_of_base_finite y L hmodel hfy_bot
          have hfxPlus_val :
              f xPlus = (((f xPlus).toReal : ℝ) : EReal) := by
            exact (EReal.coe_toReal hxPlus_top hxPlus_bot).symm
          have hgxPlus_val :
              g xPlus = (((g xPlus).toReal : ℝ) : EReal) := by
            exact
              (EReal.coe_toReal (mem_effective_domain.mp hxPlusg).ne (hg_proper.ne_bot _)).symm
          have hFxPlus :
              (f + g) xPlus = ((((f xPlus).toReal + (g xPlus).toReal : ℝ)) : EReal) := by
            rw [Pi.add_apply f g _, hfxPlus_val, hgxPlus_val]
            exact (EReal.coe_add (f xPlus).toReal (g xPlus).toReal).symm
          have hgoal :
              (f + g) x - (f + g) xPlus ≥
                ((((L : ℝ) / 2) * ‖x - xPlus‖ ^ (2 : ℕ) -
                    ((L : ℝ) / 2) * ‖x - (y : E)‖ ^ (2 : ℕ) : ℝ) : EReal) +
                  ℓ[f, x, y] := by
            rw [hFx_top_eq, hFxPlus, EReal.top_sub_coe]
            exact le_top
          simpa [xPlus] using hgoal
        · -- The remaining branch is exactly the finite-branch helper proved above.
          simpa [xPlus] using
            (fundamental_prox_grad_inequality_finite_branch
              x y L hmodel hfx_bot hfy_bot
              (by simpa [xPlus] using hxPlus_bot) hFx_top_eq)

/-- If the B2 quadratic upper model holds at the proximal-gradient step, the objective
decrease from the base point is at least the weighted squared step norm plus the diagonal
linearization defect. Comparing the base point with itself removes the comparison-distance term. -/
lemma fundamental_prox_grad_inequality_at_base_point
    (L : PosReal) (x : interior (effective_domain f))
    (hupper : proximal_gradient_backtracking_B2_accepts f g L x) :
    (f + g) x - (f + g) (T[L, f, g] x) ≥
      ((((L : ℝ) / 2) * ‖(x : E) - T[L, f, g] x‖ ^ (2 : ℕ) : ℝ) : EReal) +
        ℓ[f, (x : E), x] := by
  simpa [sub_self] using
    (fundamental_prox_grad_inequality (f := f) (g := g) (x := (x : E)) (y := x) L hupper)

/-- For a positive trial parameter `L`, the squared proximal-gradient step norm weighted by
`L / 2` equals the squared gradient-mapping norm weighted by `1 / (2 * L)` in `EReal`. -/
lemma half_step_norm_eq_gradient_mapping_term
    (L : PosReal) (x : interior (effective_domain f)) :
    ((((L : ℝ) / 2) * ‖(x : E) - T[L, f, g] x‖ ^ (2 : ℕ) : ℝ) : EReal) =
      (((1 : ℝ) / (2 * (L : ℝ)) * ‖G[L, f, g] x‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  have hL0 : (L : ℝ) ≠ 0 := (PosReal.coe_pos L).ne'
  have hreal :
      ((L : ℝ) / 2) * ‖(x : E) - T[L, f, g] x‖ ^ (2 : ℕ) =
        (1 : ℝ) / (2 * (L : ℝ)) * ‖G[L, f, g] x‖ ^ (2 : ℕ) := by
    rw [gradient_mapping_norm_sq_eq_residual_sq (f := f) (g := g) L x]
    field_simp [hL0]
  exact congrArg (fun t : ℝ ↦ (t : EReal)) hreal

/-- If `f` never takes the value `⊥` and its local quadratic upper model holds at the
proximal-gradient step, the extended-real composite objective decreases by at least
the squared gradient-mapping norm weighted by `1 / (2 * L)`. -/
theorem prox_grad_sufficient_decrease_of_upper_model
    (hf_ne_bot : ∀ y, f y ≠ ⊥)
    (L : PosReal) (x : interior (effective_domain f))
    (hupper : proximal_gradient_backtracking_B2_accepts f g L x) :
    (f + g) x - (f + g) (T[L, f, g] x) ≥
      (((1 : ℝ) / (2 * (L : ℝ)) * ‖G[L, f, g] x‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  calc
    (f + g) x - (f + g) (T[L, f, g] x) ≥
        ((((L : ℝ) / 2) * ‖(x : E) - T[L, f, g] x‖ ^ (2 : ℕ) : ℝ) : EReal) +
          ℓ[f, (x : E), x] :=
      fundamental_prox_grad_inequality_at_base_point (f := f) (g := g) L x hupper
    _ = ((((L : ℝ) / 2) * ‖(x : E) - T[L, f, g] x‖ ^ (2 : ℕ) : ℝ) : EReal) := by
      rw [prox_gradient_linearization_defect_self (f := f) hf_ne_bot x]
      simp
    _ = (((1 : ℝ) / (2 * (L : ℝ)) * ‖G[L, f, g] x‖ ^ (2 : ℕ) : ℝ) : EReal) := by
      rw [half_step_norm_eq_gradient_mapping_term (f := f) (g := g) L x]

end FundamentalProxGrad
end

public section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f g : E → EReal} {Lf : NNReal}
variable [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
variable [Fact (is_convex_function g)]
variable
    (hf_ne_bot : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f))
    (hf_toReal_smooth_on_interior_effective_domain :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)

section SufficientDecreaseRule

variable {x : ℕ → E} {L : ℕ → PosReal}
variable (htraj : is_proximal_gradient_trajectory f g x L)
variable (hrule :
  (∃ barL : ProximalGradientConstantStepsizeParameter Lf,
      L = Function.const ℕ (barL : PosReal)) ∨
    ∃ s : PosReal, ∃ γ : ProximalGradientBacktrackingDecreaseFraction,
      ∃ η : ProximalGradientBacktrackingGrowthFactor,
        uses_proximal_gradient_backtracking_B1_rule
          f g hg_effective_domain_subset_interior_f_effective_domain x L htraj s γ η)

include hf_ne_bot hf_effective_domain_convex
  hg_effective_domain_subset_interior_f_effective_domain
  hf_toReal_smooth_on_interior_effective_domain htraj hrule

omit hrule in
/-- Every positive-index proximal-gradient iterate lies in
`effective_domain g` because it is realized by the prox-gradient operator. -/
lemma proximal_gradient_positive_iterate_mem_effective_domain_g
    (k : ℕ) :
    x (k + 1) ∈ effective_domain g := by
  -- The proximal-gradient operator returns a point in the regularizer domain.
  rw [proximal_gradient_trajectory_succ_eq_operator (f := f) (g := g) htraj k]
  exact
    prox_grad_operator_mem_effective_domain_g
      (f := f) (g := g) (L := L k) (x := proximal_gradient_trajectory_iterate htraj k)

omit hf_effective_domain_convex hf_toReal_smooth_on_interior_effective_domain htraj hrule in
/-- On `effective_domain g`, the composite objective is a finite real
sum of the finite `f`- and `g`-values. -/
lemma proximal_gradient_objective_eq_real_of_mem_effective_domain_g
    {xPoint : E} (hxPoint : xPoint ∈ effective_domain g) :
    (f + g) xPoint = ((((f xPoint).toReal + (g xPoint).toReal : ℝ)) : EReal) := by
  have hfxPoint : xPoint ∈ effective_domain f := by
    exact interior_subset (hg_effective_domain_subset_interior_f_effective_domain hxPoint)
  have hfx_val :
      f xPoint = ((((f xPoint).toReal : ℝ)) : EReal) := by
    exact
      (EReal.coe_toReal (mem_effective_domain.mp hfxPoint).ne (hf_ne_bot xPoint)).symm
  have hgx_val :
      g xPoint = ((((g xPoint).toReal : ℝ)) : EReal) := by
    exact
      (EReal.coe_toReal (mem_effective_domain.mp hxPoint).ne
        (‹IsProperExtendedRealFunction g›.ne_bot xPoint)).symm
  -- Once both summands are finite, the composite objective is just the real-valued sum cast to
  -- `EReal`.
  rw [Pi.add_apply, hfx_val, hgx_val]
  simp [EReal.coe_add]

namespace ProximalGradient

omit hrule in
/-- If the current iterate lies in `effective_domain g`, then the
one-step objective gap is an ordinary real difference cast to `EReal`. -/
lemma objective_gap_eq_coe_sub_toReal
    (k : ℕ) (hxkg : x k ∈ effective_domain g) :
    (f + g) (x k) - (f + g) (x (k + 1)) =
      ((((((f + g) (x k)).toReal - ((f + g) (x (k + 1))).toReal : ℝ))) : EReal) := by
  have hxk1g :
      x (k + 1) ∈ effective_domain g :=
    proximal_gradient_positive_iterate_mem_effective_domain_g
      (f := f) (g := g)
      (hf_ne_bot := hf_ne_bot)
      (hf_effective_domain_convex := hf_effective_domain_convex)
      (hg_effective_domain_subset_interior_f_effective_domain :=
        hg_effective_domain_subset_interior_f_effective_domain)
      (hf_toReal_smooth_on_interior_effective_domain :=
        hf_toReal_smooth_on_interior_effective_domain)
      (htraj := htraj) k
  have hxk_val :
      (f + g) (x k) = ((((f (x k)).toReal + (g (x k)).toReal : ℝ)) : EReal) :=
    proximal_gradient_objective_eq_real_of_mem_effective_domain_g
      (f := f) (g := g)
      (hf_ne_bot := hf_ne_bot)
      (hg_effective_domain_subset_interior_f_effective_domain :=
        hg_effective_domain_subset_interior_f_effective_domain)
      hxkg
  have hxk1_val :
      (f + g) (x (k + 1)) = ((((f (x (k + 1))).toReal + (g (x (k + 1))).toReal : ℝ)) : EReal) :=
    proximal_gradient_objective_eq_real_of_mem_effective_domain_g
      (f := f) (g := g)
      (hf_ne_bot := hf_ne_bot)
      (hg_effective_domain_subset_interior_f_effective_domain :=
        hg_effective_domain_subset_interior_f_effective_domain)
      hxk1g
  have hxk_toReal :
      ((f + g) (x k)).toReal = (f (x k)).toReal + (g (x k)).toReal := by
    rw [hxk_val]
    simpa using EReal.toReal_coe ((f (x k)).toReal + (g (x k)).toReal)
  have hxk1_toReal :
      ((f + g) (x (k + 1))).toReal = (f (x (k + 1))).toReal + (g (x (k + 1))).toReal := by
    rw [hxk1_val]
    simpa using EReal.toReal_coe ((f (x (k + 1))).toReal + (g (x (k + 1))).toReal)
  -- Rewrite both objective values to finite real casts and then use the canonical `EReal` cast of
  -- a real difference.
  rw [hxk_toReal, hxk1_toReal, hxk_val, hxk1_val]
  simp [EReal.coe_sub]

end ProximalGradient

omit hrule in
/-- On a step whose current iterate lies in `effective_domain g`, any
nonnegative real lower bound on the one-step objective gap yields monotonicity. -/
lemma proximal_gradient_objective_step_le_of_mem_effective_domain_g
    {k : ℕ} (hxkg : x k ∈ effective_domain g) {gap : ℝ}
    (hgap :
      (f + g) (x k) - (f + g) (x (k + 1)) ≥ ((gap : ℝ) : EReal))
    (hgap_nonneg : 0 ≤ gap) :
    (f + g) (x (k + 1)) ≤ (f + g) (x k) := by
  have hxk_val :
      (f + g) (x k) = ((((f (x k)).toReal + (g (x k)).toReal : ℝ)) : EReal) :=
    proximal_gradient_objective_eq_real_of_mem_effective_domain_g
      (f := f) (g := g)
      (hf_ne_bot := hf_ne_bot)
      (hg_effective_domain_subset_interior_f_effective_domain :=
        hg_effective_domain_subset_interior_f_effective_domain)
      hxkg
  have hxk1g :
      x (k + 1) ∈ effective_domain g :=
    proximal_gradient_positive_iterate_mem_effective_domain_g
      (f := f) (g := g)
      (hf_ne_bot := hf_ne_bot)
      (hf_effective_domain_convex := hf_effective_domain_convex)
      (hg_effective_domain_subset_interior_f_effective_domain :=
        hg_effective_domain_subset_interior_f_effective_domain)
      (hf_toReal_smooth_on_interior_effective_domain :=
        hf_toReal_smooth_on_interior_effective_domain)
      (htraj := htraj) k
  have hxk1_val :
      (f + g) (x (k + 1)) = ((((f (x (k + 1))).toReal + (g (x (k + 1))).toReal : ℝ)) : EReal) :=
    proximal_gradient_objective_eq_real_of_mem_effective_domain_g
      (f := f) (g := g)
      (hf_ne_bot := hf_ne_bot)
      (hg_effective_domain_subset_interior_f_effective_domain :=
        hg_effective_domain_subset_interior_f_effective_domain)
      hxk1g
  have hgap_real :
      gap ≤
        ((f (x k)).toReal + (g (x k)).toReal) -
          ((f (x (k + 1))).toReal + (g (x (k + 1))).toReal) := by
    rw [hxk_val, hxk1_val] at hgap
    exact EReal.coe_le_coe_iff.mp (by simpa [EReal.coe_sub] using hgap)
  have hmono_real :
      (f (x (k + 1))).toReal + (g (x (k + 1))).toReal ≤
        (f (x k)).toReal + (g (x k)).toReal := by
    nlinarith
  -- Convert the real monotonicity back to the original `EReal` objective values.
  rw [hxk1_val, hxk_val]
  exact EReal.coe_le_coe_iff.mpr hmono_real

omit hrule in
/-- On a step whose current iterate lies in `effective_domain g`, any
strictly positive real lower bound on the one-step objective gap yields strict decrease. -/
lemma proximal_gradient_objective_step_lt_of_mem_effective_domain_g
    {k : ℕ} (hxkg : x k ∈ effective_domain g) {gap : ℝ}
    (hgap :
      (f + g) (x k) - (f + g) (x (k + 1)) ≥ ((gap : ℝ) : EReal))
    (hgap_pos : 0 < gap) :
    (f + g) (x (k + 1)) < (f + g) (x k) := by
  have hxk_val :
      (f + g) (x k) = ((((f (x k)).toReal + (g (x k)).toReal : ℝ)) : EReal) :=
    proximal_gradient_objective_eq_real_of_mem_effective_domain_g
      (f := f) (g := g)
      (hf_ne_bot := hf_ne_bot)
      (hg_effective_domain_subset_interior_f_effective_domain :=
        hg_effective_domain_subset_interior_f_effective_domain)
      hxkg
  have hxk1g :
      x (k + 1) ∈ effective_domain g :=
    proximal_gradient_positive_iterate_mem_effective_domain_g
      (f := f) (g := g)
      (hf_ne_bot := hf_ne_bot)
      (hf_effective_domain_convex := hf_effective_domain_convex)
      (hg_effective_domain_subset_interior_f_effective_domain :=
        hg_effective_domain_subset_interior_f_effective_domain)
      (hf_toReal_smooth_on_interior_effective_domain :=
        hf_toReal_smooth_on_interior_effective_domain)
      (htraj := htraj) k
  have hxk1_val :
      (f + g) (x (k + 1)) = ((((f (x (k + 1))).toReal + (g (x (k + 1))).toReal : ℝ)) : EReal) :=
    proximal_gradient_objective_eq_real_of_mem_effective_domain_g
      (f := f) (g := g)
      (hf_ne_bot := hf_ne_bot)
      (hg_effective_domain_subset_interior_f_effective_domain :=
        hg_effective_domain_subset_interior_f_effective_domain)
      hxk1g
  have hgap_real :
      gap ≤
        ((f (x k)).toReal + (g (x k)).toReal) -
          ((f (x (k + 1))).toReal + (g (x (k + 1))).toReal) := by
    rw [hxk_val, hxk1_val] at hgap
    exact EReal.coe_le_coe_iff.mp (by simpa [EReal.coe_sub] using hgap)
  have hmono_real :
      (f (x (k + 1))).toReal + (g (x (k + 1))).toReal <
        (f (x k)).toReal + (g (x k)).toReal := by
    nlinarith
  -- Convert the strict real inequality back to the original `EReal` objective values.
  rw [hxk1_val, hxk_val]
  exact EReal.coe_lt_coe_iff.mpr hmono_real

/-- If a proximal-gradient trajectory uses either a constant stepsize
`barL ∈ (L_f / 2, ∞)` or backtracking procedure B1, then the objective sequence `(f + g)(x^k)` is
nonincreasing. -/
theorem proximal_gradient_objective_values_antitone :
    Antitone (fun k ↦ (f + g) (x k)) := by
  -- A finite step uses the real gap. An infeasible initial iterate has objective value `⊤`.
  refine antitone_nat_of_succ_le ?_
  intro k
  rcases hrule with ⟨barL, hconst⟩ | ⟨s, γ, η, hB1⟩
  · by_cases hk0 : k = 0
    · subst hk0
      by_cases hx0g : x 0 ∈ effective_domain g
      · -- On the finite initial step, the sufficient-decrease inequality gives a nonnegative real
        -- objective gap.
        have hdecrease :=
          proximal_gradient_constant_stepsize_sufficient_decrease
            (f := f)
            (g := g)
            (Lf := Lf)
            (hf_ne_bot := hf_ne_bot)
            (hf_effective_domain_convex := hf_effective_domain_convex)
            (hg_effective_domain_subset_interior_f_effective_domain :=
              hg_effective_domain_subset_interior_f_effective_domain)
            (hf_toReal_smooth_on_interior_effective_domain :=
              hf_toReal_smooth_on_interior_effective_domain)
            barL x (by simpa [hconst] using htraj) 0
        have hcoeff_nonneg :
            0 ≤
              (((barL : ℝ) - (Lf : ℝ) / 2) / ((barL : ℝ) ^ (2 : ℕ))) *
                ‖G[barL, f, g] (proximal_gradient_trajectory_iterate
                  (by simpa [hconst] using htraj) 0)‖ ^ (2 : ℕ) := by
          have hnum_nonneg : 0 ≤ (barL : ℝ) - (Lf : ℝ) / 2 := by
            exact sub_nonneg.mpr barL.lower_bound.le
          have hden_nonneg : 0 ≤ (barL : ℝ) ^ (2 : ℕ) := by positivity
          exact mul_nonneg (div_nonneg hnum_nonneg hden_nonneg) (sq_nonneg _)
        exact
          proximal_gradient_objective_step_le_of_mem_effective_domain_g
            (f := f)
            (g := g)
            (Lf := Lf)
            (hf_ne_bot := hf_ne_bot)
            (hf_effective_domain_convex := hf_effective_domain_convex)
            (hg_effective_domain_subset_interior_f_effective_domain :=
              hg_effective_domain_subset_interior_f_effective_domain)
            (hf_toReal_smooth_on_interior_effective_domain :=
              hf_toReal_smooth_on_interior_effective_domain)
            (htraj := by simpa [hconst] using htraj)
            hx0g hdecrease hcoeff_nonneg
      · -- Outside `effective_domain g`, the initial composite objective is `⊤`, so the first
        -- monotonicity step is immediate because the successor is always feasible.
        have hgx0_top : g (x 0) = ⊤ := by
          exact le_antisymm le_top (not_lt.mp (by simpa using hx0g))
        have hFx0_top : (f + g) (x 0) = ⊤ := by
          simp [Pi.add_apply, hgx0_top, hf_ne_bot (x 0)]
        rw [hFx0_top]
        exact le_top
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hxjg :
          x (j + 1) ∈ effective_domain g :=
        proximal_gradient_positive_iterate_mem_effective_domain_g
          (f := f)
          (g := g)
          (hf_ne_bot := hf_ne_bot)
          (hf_effective_domain_convex := hf_effective_domain_convex)
          (hg_effective_domain_subset_interior_f_effective_domain :=
            hg_effective_domain_subset_interior_f_effective_domain)
          (hf_toReal_smooth_on_interior_effective_domain :=
            hf_toReal_smooth_on_interior_effective_domain)
          (htraj := htraj) j
      have hdecrease :=
        proximal_gradient_constant_stepsize_sufficient_decrease
          (f := f)
          (g := g)
          (Lf := Lf)
          (hf_ne_bot := hf_ne_bot)
          (hf_effective_domain_convex := hf_effective_domain_convex)
          (hg_effective_domain_subset_interior_f_effective_domain :=
            hg_effective_domain_subset_interior_f_effective_domain)
          (hf_toReal_smooth_on_interior_effective_domain :=
            hf_toReal_smooth_on_interior_effective_domain)
          barL x (by simpa [hconst] using htraj) (j + 1)
      have hcoeff_nonneg :
          0 ≤
            (((barL : ℝ) - (Lf : ℝ) / 2) / ((barL : ℝ) ^ (2 : ℕ))) *
              ‖G[barL, f, g] (proximal_gradient_trajectory_iterate
                (by simpa [hconst] using htraj) (j + 1))‖ ^ (2 : ℕ) := by
        have hnum_nonneg : 0 ≤ (barL : ℝ) - (Lf : ℝ) / 2 := by
          exact sub_nonneg.mpr barL.lower_bound.le
        have hden_nonneg : 0 ≤ (barL : ℝ) ^ (2 : ℕ) := by positivity
        exact mul_nonneg (div_nonneg hnum_nonneg hden_nonneg) (sq_nonneg _)
      simpa [Nat.add_assoc] using
        proximal_gradient_objective_step_le_of_mem_effective_domain_g
          (f := f)
          (g := g)
          (Lf := Lf)
          (hf_ne_bot := hf_ne_bot)
          (hf_effective_domain_convex := hf_effective_domain_convex)
          (hg_effective_domain_subset_interior_f_effective_domain :=
            hg_effective_domain_subset_interior_f_effective_domain)
          (hf_toReal_smooth_on_interior_effective_domain :=
            hf_toReal_smooth_on_interior_effective_domain)
          (htraj := by simpa [hconst] using htraj)
          hxjg hdecrease hcoeff_nonneg
  · -- In the B1 branch, every iterate already comes with the required feasibility certificate.
    have hkB1 :
        ∃ hxk : (proximal_gradient_trajectory_iterate htraj k : E) ∈ effective_domain g,
          ∃ i : ℕ,
            is_backtracking_procedure_B1_index
              f g s γ η
              hg_effective_domain_subset_interior_f_effective_domain
              ⟨(proximal_gradient_trajectory_iterate htraj k : E), hxk⟩ i ∧
            L k = proximal_gradient_backtracking_trial_stepsize s η i := hB1 k
    rcases hkB1 with ⟨hxk, i, hi, hLk⟩
    have hdecrease :=
      proximal_gradient_backtracking_B1_sufficient_decrease
        (f := f)
        (g := g)
        (Lf := Lf)
        (hf_ne_bot := hf_ne_bot)
        (hf_effective_domain_convex := hf_effective_domain_convex)
        (hg_effective_domain_subset_interior_f_effective_domain :=
          hg_effective_domain_subset_interior_f_effective_domain)
        (hf_toReal_smooth_on_interior_effective_domain :=
          hf_toReal_smooth_on_interior_effective_domain)
        s γ η x L htraj hB1 k
    have hcoeff_nonneg :
        0 ≤
          ((γ : ℝ) / max (s : ℝ) (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ))))) *
            ‖G[s, f, g] (proximal_gradient_trajectory_iterate htraj k)‖ ^ (2 : ℕ) := by
      have hden_pos :
          0 < max (s : ℝ) (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ)))) := by
        exact lt_of_lt_of_le s.2 (le_max_left _ _)
      exact mul_nonneg (div_nonneg (le_of_lt γ.1.2) (le_of_lt hden_pos)) (sq_nonneg _)
    exact
      proximal_gradient_objective_step_le_of_mem_effective_domain_g
        (f := f)
        (g := g)
        (Lf := Lf)
        (hf_ne_bot := hf_ne_bot)
        (hf_effective_domain_convex := hf_effective_domain_convex)
        (hg_effective_domain_subset_interior_f_effective_domain :=
          hg_effective_domain_subset_interior_f_effective_domain)
        (hf_toReal_smooth_on_interior_effective_domain :=
          hf_toReal_smooth_on_interior_effective_domain)
        (htraj := htraj)
        (by simpa [proximal_gradient_trajectory_iterate] using hxk)
        hdecrease hcoeff_nonneg

section

variable [FiniteDimensional ℝ E]

omit hrule in
/-- If the gradient mapping vanishes at the `k`-th iterate, then the
proximal-gradient update fixes that iterate. -/
lemma proximal_gradient_iterate_succ_eq_self_of_gradient_mapping_eq_zero
    (k : ℕ)
    (hzero : G[L k, f, g] (proximal_gradient_trajectory_iterate htraj k) = 0) :
    x (k + 1) = x k := by
  have hfixed :
      T[L k, f, g] (proximal_gradient_trajectory_iterate htraj k) =
        (proximal_gradient_trajectory_iterate htraj k : E) := by
    -- Zero residual means the prox-gradient operator leaves the current iterate unchanged.
    rw [gradient_mapping_apply] at hzero
    rcases smul_eq_zero.mp hzero with hLzero | hsub
    · exact False.elim ((L k).2.ne' hLzero)
    · exact (sub_eq_zero.mp hsub).symm
  -- Rewrite the realized successor as the prox-gradient operator output and then use the fixed
  -- point identity.
  calc
    x (k + 1) = T[L k, f, g] (proximal_gradient_trajectory_iterate htraj k) := by
      exact proximal_gradient_trajectory_succ_eq_operator (f := f) (g := g) htraj k
    _ = (proximal_gradient_trajectory_iterate htraj k : E) := hfixed
    _ = x k := rfl

omit hrule in
/-- Vanishing of the gradient mapping at the `k`-th iterate is
equivalent to stationarity of that iterate for the composite objective. -/
lemma proximal_gradient_iterate_stationary_iff_gradient_mapping_eq_zero
    (L0 : PosReal) (k : ℕ) :
    G[L0, f, g] (proximal_gradient_trajectory_iterate htraj k) = 0 ↔
      is_stationary_point f g (x k) := by
  let xk := proximal_gradient_trajectory_iterate htraj k
  have hdiff : is_differentiable_at f (xk : E) :=
    is_differentiable_at_of_mem_interior_effective_domain
      hf_ne_bot
      hf_toReal_smooth_on_interior_effective_domain
      xk.property
  -- The stationarity criterion applies directly to the realized iterate `x^k`.
  simpa [xk, proximal_gradient_trajectory_iterate] using
    (gradient_mapping_eq_zero_iff_is_stationary_point
      (f := f) (g := g) L0 xk hdiff)

/-- For a proximal-gradient trajectory using a constant curvature above `L_f / 2`
or B1 backtracking, the composite objective decreases
strictly exactly when the current iterate `x^k` is not stationary for the composite problem
`min_x {f(x) + g(x)}`. -/
theorem proximal_gradient_step_strict_decrease_iff_not_stationary
    (k : ℕ) :
    (f + g) (x (k + 1)) < (f + g) (x k) ↔
      ¬ is_stationary_point f g (x k) := by
  -- Use the finite gap on feasible steps and the infinite objective at an infeasible start.
  rcases hrule with ⟨barL, hconst⟩ | ⟨s, γ, η, hB1⟩
  · constructor
    · intro hlt hstat
      have hzero :
          G[barL, f, g] (proximal_gradient_trajectory_iterate
            (by simpa [hconst] using htraj) k) = 0 := by
        exact
          (proximal_gradient_iterate_stationary_iff_gradient_mapping_eq_zero
            (f := f)
            (g := g)
            (Lf := Lf)
            (hf_ne_bot := hf_ne_bot)
            (hf_effective_domain_convex := hf_effective_domain_convex)
            (hg_effective_domain_subset_interior_f_effective_domain :=
              hg_effective_domain_subset_interior_f_effective_domain)
            (hf_toReal_smooth_on_interior_effective_domain :=
              hf_toReal_smooth_on_interior_effective_domain)
            (htraj := by simpa [hconst] using htraj)
            (L0 := barL) (k := k)).mpr hstat
      have hfixed :
          x (k + 1) = x k :=
        proximal_gradient_iterate_succ_eq_self_of_gradient_mapping_eq_zero
          (f := f)
          (g := g)
          (Lf := Lf)
          (hf_ne_bot := hf_ne_bot)
          (hf_effective_domain_convex := hf_effective_domain_convex)
          (hg_effective_domain_subset_interior_f_effective_domain :=
            hg_effective_domain_subset_interior_f_effective_domain)
          (hf_toReal_smooth_on_interior_effective_domain :=
            hf_toReal_smooth_on_interior_effective_domain)
          (htraj := by simpa [hconst] using htraj)
          k hzero
      rw [hfixed] at hlt
      exact (lt_irrefl _ hlt).elim
    · intro hnotstat
      by_cases hk0 : k = 0
      · subst hk0
        by_cases hx0g : x 0 ∈ effective_domain g
        · have hdecrease :=
            proximal_gradient_constant_stepsize_sufficient_decrease
              (f := f)
              (g := g)
              (Lf := Lf)
              (hf_ne_bot := hf_ne_bot)
              (hf_effective_domain_convex := hf_effective_domain_convex)
              (hg_effective_domain_subset_interior_f_effective_domain :=
                hg_effective_domain_subset_interior_f_effective_domain)
              (hf_toReal_smooth_on_interior_effective_domain :=
                hf_toReal_smooth_on_interior_effective_domain)
              barL x (by simpa [hconst] using htraj) 0
          have hnonzero :
              G[barL, f, g] (proximal_gradient_trajectory_iterate
                (by simpa [hconst] using htraj) 0) ≠ 0 := by
            intro hzero
            exact hnotstat <|
              (proximal_gradient_iterate_stationary_iff_gradient_mapping_eq_zero
                (f := f)
                (g := g)
                (Lf := Lf)
                (hf_ne_bot := hf_ne_bot)
                (hf_effective_domain_convex := hf_effective_domain_convex)
                (hg_effective_domain_subset_interior_f_effective_domain :=
                  hg_effective_domain_subset_interior_f_effective_domain)
                (hf_toReal_smooth_on_interior_effective_domain :=
                  hf_toReal_smooth_on_interior_effective_domain)
                (htraj := by simpa [hconst] using htraj)
                (L0 := barL) (k := 0)).mp hzero
          have hcoeff_pos :
              0 <
                (((barL : ℝ) - (Lf : ℝ) / 2) / ((barL : ℝ) ^ (2 : ℕ))) *
                  ‖G[barL, f, g] (proximal_gradient_trajectory_iterate
                    (by simpa [hconst] using htraj) 0)‖ ^ (2 : ℕ) := by
            have hnum_pos : 0 < (barL : ℝ) - (Lf : ℝ) / 2 := by
              exact sub_pos.mpr barL.lower_bound
            have hden_pos : 0 < (barL : ℝ) ^ (2 : ℕ) := by
              nlinarith [show 0 < ((barL : PosReal) : ℝ) from (barL : PosReal).2]
            have hnorm_sq_pos :
                0 <
                  ‖G[barL, f, g] (proximal_gradient_trajectory_iterate
                    (by simpa [hconst] using htraj) 0)‖ ^ (2 : ℕ) := by
              exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hnonzero)
            exact mul_pos (div_pos hnum_pos hden_pos) hnorm_sq_pos
          exact
            proximal_gradient_objective_step_lt_of_mem_effective_domain_g
              (f := f)
              (g := g)
              (Lf := Lf)
              (hf_ne_bot := hf_ne_bot)
              (hf_effective_domain_convex := hf_effective_domain_convex)
              (hg_effective_domain_subset_interior_f_effective_domain :=
                hg_effective_domain_subset_interior_f_effective_domain)
              (hf_toReal_smooth_on_interior_effective_domain :=
                hf_toReal_smooth_on_interior_effective_domain)
              (htraj := by simpa [hconst] using htraj)
              hx0g hdecrease hcoeff_pos
        · have hgx0_top : g (x 0) = ⊤ := by
            exact le_antisymm le_top (not_lt.mp (by simpa using hx0g))
          have hFx0_top : (f + g) (x 0) = ⊤ := by
            simp [Pi.add_apply, hgx0_top, hf_ne_bot (x 0)]
          have hx1g :
              x 1 ∈ effective_domain g :=
            proximal_gradient_positive_iterate_mem_effective_domain_g
              (f := f)
              (g := g)
              (hf_ne_bot := hf_ne_bot)
              (hf_effective_domain_convex := hf_effective_domain_convex)
              (hg_effective_domain_subset_interior_f_effective_domain :=
                hg_effective_domain_subset_interior_f_effective_domain)
              (hf_toReal_smooth_on_interior_effective_domain :=
                hf_toReal_smooth_on_interior_effective_domain)
              (htraj := htraj) 0
          have hFx1_val :
              (f + g) (x 1) = ((((f (x 1)).toReal + (g (x 1)).toReal : ℝ)) : EReal) :=
            proximal_gradient_objective_eq_real_of_mem_effective_domain_g
              (f := f)
              (g := g)
              (hf_ne_bot := hf_ne_bot)
              (hg_effective_domain_subset_interior_f_effective_domain :=
                hg_effective_domain_subset_interior_f_effective_domain)
              hx1g
          rw [hFx1_val, hFx0_top]
          simpa using EReal.coe_lt_top ((f (x 1)).toReal + (g (x 1)).toReal)
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have hxjg :
            x (j + 1) ∈ effective_domain g :=
          proximal_gradient_positive_iterate_mem_effective_domain_g
            (f := f)
            (g := g)
            (hf_ne_bot := hf_ne_bot)
            (hf_effective_domain_convex := hf_effective_domain_convex)
            (hg_effective_domain_subset_interior_f_effective_domain :=
              hg_effective_domain_subset_interior_f_effective_domain)
            (hf_toReal_smooth_on_interior_effective_domain :=
              hf_toReal_smooth_on_interior_effective_domain)
            (htraj := htraj) j
        have hdecrease :=
          proximal_gradient_constant_stepsize_sufficient_decrease
            (f := f)
            (g := g)
            (Lf := Lf)
            (hf_ne_bot := hf_ne_bot)
            (hf_effective_domain_convex := hf_effective_domain_convex)
            (hg_effective_domain_subset_interior_f_effective_domain :=
              hg_effective_domain_subset_interior_f_effective_domain)
            (hf_toReal_smooth_on_interior_effective_domain :=
              hf_toReal_smooth_on_interior_effective_domain)
            barL x (by simpa [hconst] using htraj) (j + 1)
        have hnonzero :
            G[barL, f, g] (proximal_gradient_trajectory_iterate
              (by simpa [hconst] using htraj) (j + 1)) ≠ 0 := by
          intro hzero
          exact hnotstat <|
            (proximal_gradient_iterate_stationary_iff_gradient_mapping_eq_zero
              (f := f)
              (g := g)
              (Lf := Lf)
              (hf_ne_bot := hf_ne_bot)
              (hf_effective_domain_convex := hf_effective_domain_convex)
              (hg_effective_domain_subset_interior_f_effective_domain :=
                hg_effective_domain_subset_interior_f_effective_domain)
              (hf_toReal_smooth_on_interior_effective_domain :=
                hf_toReal_smooth_on_interior_effective_domain)
              (htraj := by simpa [hconst] using htraj)
              (L0 := barL) (k := j + 1)).mp hzero
        have hcoeff_pos :
            0 <
              (((barL : ℝ) - (Lf : ℝ) / 2) / ((barL : ℝ) ^ (2 : ℕ))) *
                ‖G[barL, f, g] (proximal_gradient_trajectory_iterate
                  (by simpa [hconst] using htraj) (j + 1))‖ ^ (2 : ℕ) := by
          have hnum_pos : 0 < (barL : ℝ) - (Lf : ℝ) / 2 := by
            exact sub_pos.mpr barL.lower_bound
          have hden_pos : 0 < (barL : ℝ) ^ (2 : ℕ) := by
            nlinarith [show 0 < ((barL : PosReal) : ℝ) from (barL : PosReal).2]
          have hnorm_sq_pos :
              0 <
                ‖G[barL, f, g] (proximal_gradient_trajectory_iterate
                  (by simpa [hconst] using htraj) (j + 1))‖ ^ (2 : ℕ) := by
            exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hnonzero)
          exact mul_pos (div_pos hnum_pos hden_pos) hnorm_sq_pos
        simpa [Nat.add_assoc] using
          proximal_gradient_objective_step_lt_of_mem_effective_domain_g
            (f := f)
            (g := g)
            (Lf := Lf)
            (hf_ne_bot := hf_ne_bot)
            (hf_effective_domain_convex := hf_effective_domain_convex)
            (hg_effective_domain_subset_interior_f_effective_domain :=
              hg_effective_domain_subset_interior_f_effective_domain)
            (hf_toReal_smooth_on_interior_effective_domain :=
              hf_toReal_smooth_on_interior_effective_domain)
            (htraj := by simpa [hconst] using htraj)
            hxjg hdecrease hcoeff_pos
  · constructor
    · intro hlt hstat
      have hzero :
          G[L k, f, g] (proximal_gradient_trajectory_iterate htraj k) = 0 := by
        exact
          (proximal_gradient_iterate_stationary_iff_gradient_mapping_eq_zero
            (f := f)
            (g := g)
            (Lf := Lf)
            (hf_ne_bot := hf_ne_bot)
            (hf_effective_domain_convex := hf_effective_domain_convex)
            (hg_effective_domain_subset_interior_f_effective_domain :=
              hg_effective_domain_subset_interior_f_effective_domain)
            (hf_toReal_smooth_on_interior_effective_domain :=
              hf_toReal_smooth_on_interior_effective_domain)
            (htraj := htraj)
            (L0 := L k) (k := k)).mpr hstat
      have hfixed :
          x (k + 1) = x k :=
        proximal_gradient_iterate_succ_eq_self_of_gradient_mapping_eq_zero
          (f := f)
          (g := g)
          (Lf := Lf)
          (hf_ne_bot := hf_ne_bot)
          (hf_effective_domain_convex := hf_effective_domain_convex)
          (hg_effective_domain_subset_interior_f_effective_domain :=
            hg_effective_domain_subset_interior_f_effective_domain)
          (hf_toReal_smooth_on_interior_effective_domain :=
            hf_toReal_smooth_on_interior_effective_domain)
          (htraj := htraj)
          k hzero
      rw [hfixed] at hlt
      exact (lt_irrefl _ hlt).elim
    · intro hnotstat
      have hkB1 :
          ∃ hxk : (proximal_gradient_trajectory_iterate htraj k : E) ∈ effective_domain g,
            ∃ i : ℕ,
              is_backtracking_procedure_B1_index
                f g s γ η
                hg_effective_domain_subset_interior_f_effective_domain
                ⟨(proximal_gradient_trajectory_iterate htraj k : E), hxk⟩ i ∧
              L k = proximal_gradient_backtracking_trial_stepsize s η i := hB1 k
      rcases hkB1 with ⟨hxk, i, hi, hLk⟩
      have hdecrease :=
        proximal_gradient_backtracking_B1_sufficient_decrease
          (f := f)
          (g := g)
          (Lf := Lf)
          (hf_ne_bot := hf_ne_bot)
          (hf_effective_domain_convex := hf_effective_domain_convex)
          (hg_effective_domain_subset_interior_f_effective_domain :=
            hg_effective_domain_subset_interior_f_effective_domain)
          (hf_toReal_smooth_on_interior_effective_domain :=
            hf_toReal_smooth_on_interior_effective_domain)
          s γ η x L htraj hB1 k
      have hnonzero :
          G[s, f, g] (proximal_gradient_trajectory_iterate htraj k) ≠ 0 := by
        intro hzero
        exact hnotstat <|
          (proximal_gradient_iterate_stationary_iff_gradient_mapping_eq_zero
            (f := f)
            (g := g)
            (Lf := Lf)
            (hf_ne_bot := hf_ne_bot)
            (hf_effective_domain_convex := hf_effective_domain_convex)
            (hg_effective_domain_subset_interior_f_effective_domain :=
              hg_effective_domain_subset_interior_f_effective_domain)
            (hf_toReal_smooth_on_interior_effective_domain :=
              hf_toReal_smooth_on_interior_effective_domain)
            (htraj := htraj)
            (L0 := s) (k := k)).mp hzero
      have hden_pos :
          0 < max (s : ℝ) (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ)))) := by
        exact lt_of_lt_of_le s.2 (le_max_left _ _)
      have hcoeff_pos :
          0 <
            ((γ : ℝ) / max (s : ℝ) (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ))))) *
              ‖G[s, f, g] (proximal_gradient_trajectory_iterate htraj k)‖ ^ (2 : ℕ) := by
        have hnorm_sq_pos :
            0 < ‖G[s, f, g] (proximal_gradient_trajectory_iterate htraj k)‖ ^ (2 : ℕ) := by
          exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hnonzero)
        exact mul_pos (div_pos γ.1.2 hden_pos) hnorm_sq_pos
      exact
        proximal_gradient_objective_step_lt_of_mem_effective_domain_g
          (f := f)
          (g := g)
          (Lf := Lf)
          (hf_ne_bot := hf_ne_bot)
          (hf_effective_domain_convex := hf_effective_domain_convex)
          (hg_effective_domain_subset_interior_f_effective_domain :=
            hg_effective_domain_subset_interior_f_effective_domain)
          (hf_toReal_smooth_on_interior_effective_domain :=
            hf_toReal_smooth_on_interior_effective_domain)
          (htraj := htraj)
          (by simpa [proximal_gradient_trajectory_iterate] using hxk)
          hdecrease hcoeff_pos

end

end SufficientDecreaseRule

section

variable {FOpt : ℝ}

namespace ProximalGradient

/-- A finite composite-objective gap to the lower bound `FOpt` is the
cast of the corresponding real difference. -/
lemma optimality_gap_eq_coe_sub_toReal
    (hf_ne_bot_local : ∀ y, f y ≠ ⊥)
    (hg_subset_local : effective_domain g ⊆ interior (effective_domain f))
    {xPoint : E} (hxPoint : xPoint ∈ effective_domain g) :
    (((((f + g) xPoint).toReal - FOpt : ℝ) : EReal)) =
      (f + g) xPoint - (FOpt : EReal) := by
  have hxPoint_val :
      (f + g) xPoint = ((((f xPoint).toReal + (g xPoint).toReal : ℝ)) : EReal) :=
    proximal_gradient_objective_eq_real_of_mem_effective_domain_g
      (f := f)
      (g := g)
      (hf_ne_bot := hf_ne_bot_local)
      (hg_effective_domain_subset_interior_f_effective_domain := hg_subset_local)
      hxPoint
  have hxPoint_toReal :
      ((f + g) xPoint).toReal = (f xPoint).toReal + (g xPoint).toReal := by
    rw [hxPoint_val]
    simpa using EReal.toReal_coe ((f xPoint).toReal + (g xPoint).toReal)
  -- Rewrite the finite objective value through its real representative before subtracting `FOpt`.
  rw [hxPoint_toReal, hxPoint_val]
  simp [EReal.coe_sub]

end ProximalGradient

/-- Any feasible iterate has composite objective value at least the
optimal lower bound `FOpt`. -/
lemma proximal_gradient_toReal_ge_FOpt_of_isGLB
    (hFOpt : IsGLB (Set.range (f + g)) (FOpt : EReal))
    (hf_ne_bot_local : ∀ y, f y ≠ ⊥)
    (hg_subset_local : effective_domain g ⊆ interior (effective_domain f))
    {xPoint : E} (hxPoint : xPoint ∈ effective_domain g) :
    FOpt ≤ ((f + g) xPoint).toReal := by
  have hxPoint_val :
      (f + g) xPoint = ((((f xPoint).toReal + (g xPoint).toReal : ℝ)) : EReal) :=
    proximal_gradient_objective_eq_real_of_mem_effective_domain_g
      (f := f)
      (g := g)
      (hf_ne_bot := hf_ne_bot_local)
      (hg_effective_domain_subset_interior_f_effective_domain := hg_subset_local)
      hxPoint
  have hxPoint_toReal :
      ((f + g) xPoint).toReal = (f xPoint).toReal + (g xPoint).toReal := by
    rw [hxPoint_val]
    simpa using EReal.toReal_coe ((f xPoint).toReal + (g xPoint).toReal)
  have hxPoint_finite :
      ((((f + g) xPoint).toReal : ℝ) : EReal) = (f + g) xPoint := by
    rw [hxPoint_toReal, hxPoint_val]
  have hlower : (FOpt : EReal) ≤ (f + g) xPoint := hFOpt.1 ⟨xPoint, rfl⟩
  -- Once the feasible objective value is known to be finite, the `EReal` lower bound reads as a
  -- plain real inequality.
  rw [← hxPoint_finite] at hlower
  exact EReal.coe_le_coe_iff.mp hlower

/-- Converting a one-step `EReal` sufficient-decrease estimate to the
finite real layer only requires feasibility of the current iterate. -/
lemma proximal_gradient_real_step_gap_lower_bound_of_mem_effective_domain_g
    (hf_ne_bot_local : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex_local : Convex ℝ (effective_domain f))
    (hg_subset_local : effective_domain g ⊆ interior (effective_domain f))
    (hf_smooth_local :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L)
    (k : ℕ) (hxkg : x k ∈ effective_domain g) {gap : ℝ}
    (hgap :
      (f + g) (x k) - (f + g) (x (k + 1)) ≥ ((gap : ℝ) : EReal)) :
    gap ≤ ((f + g) (x k)).toReal - ((f + g) (x (k + 1))).toReal := by
  have hgap' : ((gap : ℝ) : EReal) ≤ (f + g) (x k) - (f + g) (x (k + 1)) := by
    simpa using hgap
  -- The objective-gap bridge isolates the whole `EReal` transport in one rewrite.
  have hgap'' :
      ((gap : ℝ) : EReal) ≤
        (((((f + g) (x k)).toReal - ((f + g) (x (k + 1))).toReal : ℝ)) : EReal) := by
    have htmp : ((gap : ℝ) : EReal) ≤ (f + g) (x k) - (f + g) (x (k + 1)) := hgap'
    rw [ProximalGradient.objective_gap_eq_coe_sub_toReal
      (f := f)
      (g := g)
      (Lf := Lf)
      (hf_ne_bot := hf_ne_bot_local)
      (hf_effective_domain_convex := hf_effective_domain_convex_local)
      (hg_effective_domain_subset_interior_f_effective_domain := hg_subset_local)
      (hf_toReal_smooth_on_interior_effective_domain := hf_smooth_local)
      (htraj := htraj)
      k hxkg] at htmp
    exact htmp
  exact EReal.coe_le_coe_iff.mp hgap''

namespace ProximalGradient

/-- If the current iterate is feasible in the constant-stepsize regime,
then the one-step sufficient-decrease inequality can be rewritten on the finite real layer. -/
lemma constant_step_sufficient_decrease_of_mem
    (hf_ne_bot_local : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex_local : Convex ℝ (effective_domain f))
    (hg_subset_local : effective_domain g ⊆ interior (effective_domain f))
    (hf_smooth_local :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    {x : ℕ → E} (barL : ProximalGradientConstantStepsizeParameter Lf)
    (htraj : is_proximal_gradient_trajectory f g x (Function.const ℕ barL))
    (k : ℕ) (hxkg : x k ∈ effective_domain g) :
    (((barL : ℝ) - (Lf : ℝ) / 2) / ((barL : ℝ) ^ (2 : ℕ))) *
        ‖G[barL, f, g] (proximal_gradient_trajectory_iterate htraj k)‖ ^ (2 : ℕ) ≤
      ((f + g) (x k)).toReal - ((f + g) (x (k + 1))).toReal := by
  -- Convert the sufficient-decrease estimate at step `k` through the real-gap bridge.
  exact
    proximal_gradient_real_step_gap_lower_bound_of_mem_effective_domain_g
      (f := f)
      (g := g)
      (Lf := Lf)
      (hf_ne_bot_local := hf_ne_bot_local)
      (hf_effective_domain_convex_local := hf_effective_domain_convex_local)
      (hg_subset_local := hg_subset_local)
      (hf_smooth_local := hf_smooth_local)
      (htraj := htraj)
      (k := k)
      hxkg
      (proximal_gradient_constant_stepsize_sufficient_decrease
        (f := f)
        (g := g)
        (Lf := Lf)
        (hf_ne_bot := hf_ne_bot_local)
        (hf_effective_domain_convex := hf_effective_domain_convex_local)
        (hg_effective_domain_subset_interior_f_effective_domain := hg_subset_local)
        (hf_toReal_smooth_on_interior_effective_domain := hf_smooth_local)
        barL x htraj k)

end ProximalGradient

/-- In the constant-stepsize regime, each positive iterate satisfies
the real sufficient-decrease estimate from index `k + 1` to `k + 2`. -/
lemma proximal_gradient_constant_stepsize_real_sufficient_decrease
    (hf_ne_bot_local : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex_local : Convex ℝ (effective_domain f))
    (hg_subset_local : effective_domain g ⊆ interior (effective_domain f))
    (hf_smooth_local :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    {x : ℕ → E} (barL : ProximalGradientConstantStepsizeParameter Lf)
    (htraj : is_proximal_gradient_trajectory f g x (Function.const ℕ barL))
    (k : ℕ) :
    (((barL : ℝ) - (Lf : ℝ) / 2) / ((barL : ℝ) ^ (2 : ℕ))) *
        ‖G[barL, f, g] (proximal_gradient_trajectory_iterate htraj (k + 1))‖ ^ (2 : ℕ) ≤
      ((f + g) (x (k + 1))).toReal - ((f + g) (x (k + 2))).toReal := by
  have hxk1g :
      x (k + 1) ∈ effective_domain g :=
    proximal_gradient_positive_iterate_mem_effective_domain_g
      (f := f)
      (g := g)
      (hf_ne_bot := hf_ne_bot_local)
      (hf_effective_domain_convex := hf_effective_domain_convex_local)
      (hg_effective_domain_subset_interior_f_effective_domain := hg_subset_local)
      (hf_toReal_smooth_on_interior_effective_domain := hf_smooth_local)
      (htraj := htraj)
      k
  -- Specialize the unshifted real-gap bridge at the positive iterate `x^(k+1)`.
  simpa [Nat.add_assoc] using
    ProximalGradient.constant_step_sufficient_decrease_of_mem
      hf_ne_bot_local
      hf_effective_domain_convex_local
      hg_subset_local
      hf_smooth_local
      barL htraj (k + 1) hxk1g

/-- In the backtracking-B1 regime, each iterate satisfies the real
sufficient-decrease estimate in terms of the gradient mapping at the initial trial curvature. -/
lemma proximal_gradient_backtracking_B1_real_sufficient_decrease
    (hf_ne_bot_local : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex_local : Convex ℝ (effective_domain f))
    (hg_subset_local : effective_domain g ⊆ interior (effective_domain f))
    (hf_smooth_local :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L)
    (s : PosReal) (γ : ProximalGradientBacktrackingDecreaseFraction)
    (η : ProximalGradientBacktrackingGrowthFactor)
    (hB1 : uses_proximal_gradient_backtracking_B1_rule
      f g hg_effective_domain_subset_interior_f_effective_domain x L htraj s γ η)
    (k : ℕ) :
    (γ : ℝ) / max (s : ℝ) (((η : ℝ) * (Lf : ℝ)) / (2 * (1 - (γ : ℝ)))) *
        ‖G[s, f, g] (proximal_gradient_trajectory_iterate htraj k)‖ ^ (2 : ℕ) ≤
      ((f + g) (x k)).toReal - ((f + g) (x (k + 1))).toReal := by
  have hxkg :
      x k ∈ effective_domain g :=
    proximal_gradient_backtracking_iterate_mem_effective_domain_g
      (f := f)
      (g := g)
      (hg_effective_domain_subset_interior_f_effective_domain := hg_subset_local)
      (htraj := htraj)
      s γ η hB1 k
  -- Rewrite the B1 sufficient-decrease estimate through the real-gap bridge.
  exact
    proximal_gradient_real_step_gap_lower_bound_of_mem_effective_domain_g
      (f := f)
      (g := g)
      (Lf := Lf)
      (hf_ne_bot_local := hf_ne_bot_local)
      (hf_effective_domain_convex_local := hf_effective_domain_convex_local)
      (hg_subset_local := hg_subset_local)
      (hf_smooth_local := hf_smooth_local)
      (htraj := htraj)
      (k := k)
      hxkg
      (proximal_gradient_backtracking_B1_sufficient_decrease
        (f := f)
        (g := g)
        (Lf := Lf)
        (hf_ne_bot := hf_ne_bot_local)
        (hf_effective_domain_convex := hf_effective_domain_convex_local)
        (hg_effective_domain_subset_interior_f_effective_domain := hg_subset_local)
        (hf_toReal_smooth_on_interior_effective_domain := hf_smooth_local)
        s γ η x L htraj hB1 k)

end

section

variable [FiniteDimensional ℝ E]

/-- The norm of one proximal-gradient displacement is exactly the norm
of the corresponding gradient mapping divided by the current stepsize. -/
lemma proximal_gradient_step_norm_eq_gradient_mapping_norm_div_stepsize
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L)
    (k : ℕ) :
    ‖x (k + 1) - x k‖ =
      ‖G[L k, f, g] (proximal_gradient_trajectory_iterate htraj k)‖ / (L k : ℝ) := by
  have hstep_eq :
      x (k + 1) =
        T[L k, f, g] (proximal_gradient_trajectory_iterate htraj k) := by
    -- Rewrite the realized successor to the canonical prox-gradient operator output.
    exact proximal_gradient_trajectory_succ_eq_operator (f := f) (g := g) htraj k
  have hprox_eq :
      T[L k, f, g] (proximal_gradient_trajectory_iterate htraj k) =
        x k -
          (1 / (L k : ℝ)) •
            G[L k, f, g] (proximal_gradient_trajectory_iterate htraj k) := by
    -- The operator identity expresses the update as a scaled residual correction.
    simpa using!
      prox_grad_operator_eq_sub_gradient_mapping
        (f := f)
        (g := g)
        (L := L k)
        (x := proximal_gradient_trajectory_iterate htraj k)
  calc
    ‖x (k + 1) - x k‖ =
        ‖T[L k, f, g] (proximal_gradient_trajectory_iterate htraj k) - x k‖ := by
      rw [hstep_eq]
    _ = ‖-((1 / (L k : ℝ)) • G[L k, f, g] (proximal_gradient_trajectory_iterate htraj k))‖ := by
      rw [hprox_eq]
      abel
    _ = ‖(1 / (L k : ℝ)) • G[L k, f, g] (proximal_gradient_trajectory_iterate htraj k)‖ := by
      simp
    _ = |1 / (L k : ℝ)| * ‖G[L k, f, g] (proximal_gradient_trajectory_iterate htraj k)‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    _ = ‖G[L k, f, g] (proximal_gradient_trajectory_iterate htraj k)‖ / (L k : ℝ) := by
      rw [abs_of_pos (one_div_pos.mpr (L k).2)]
      simp [div_eq_mul_inv, mul_comm]

end

end

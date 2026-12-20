/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ProximalGradient.FISTA
public import ReasLib.Optimization.Problems.ConvexCompositeSmooth
import ReasLib.Optimization.Algorithms.ProximalGradient.ERealDescent

/-!
# Objective-gap rate for FISTA

The FISTA comparison point mixes a minimizer and the current iterate
using the reciprocal momentum. The accepted quadratic model and the
momentum recurrence make the energy consisting of squared residual
distance and a weighted objective gap nonincreasing.

With constant curvature or B3 backtracking, the gap at positive
indices is bounded by `2 α Lf ‖x₀ - x⋆‖² / (k + 1)²`, where `α`
controls the curvature estimates relative to the smoothness bound `Lf`.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

@[expose] public section

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f : E → ℝ} {g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}

/-- The FISTA Lyapunov residual relative to `xStar` satisfies
`u^0 = x^0 - xStar` and
`u^(k+1) = t_k x^(k+1) - (xStar + (t_k - 1) x^k)`. -/
def fista_reference_residual
    (hproblem : IsFastProximalGradientProblem f g XStar FOpt Lf)
    (x0 : E) (L : ℕ → PosReal) (xStar : E) : ℕ → E
  | 0 => x0 - xStar
  | k + 1 =>
      let t := @fista_t E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L k
      let x := @fista_x E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L
      t • x (k + 1) - (xStar + (t - 1) • x k)

/-- The first FISTA Lyapunov residual is
`u^1 = x^1 - xStar`. -/
@[simp] theorem fista_reference_residual_one
    (hproblem : IsFastProximalGradientProblem f g XStar FOpt Lf)
    (x0 : E) (L : ℕ → PosReal) (xStar : E) :
    fista_reference_residual hproblem x0 L xStar 1 =
      (@fista_x E _ _ _ f g
        hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L) 1 - xStar := by
  -- Evaluate the residual at the first positive index and simplify `t_0 = 1`.
  simp [fista_reference_residual]

variable [hproblem : IsFastProximalGradientProblem f g XStar FOpt Lf]
variable (x0 : E) (L : ℕ → PosReal) {α : ℝ} {xStar : E}

/-- Every positive FISTA iterate lies in the effective domain of the regularizer `g`. -/
theorem fista_positive_iterate_mem_effective_domain
    {n : ℕ} (hn : 1 ≤ n) :
    (@fista_x E _ _ _ f g
      hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L) n ∈ effective_domain g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  -- Positive FISTA iterates are prox-gradient points, so they are feasible for `g`.
  simpa only [Nat.add_comm 1 k, fista_x_succ] using
    (@prox_grad_operator_mem_effective_domain_g E _ _ _ f.toEReal g
      hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ (L k)
      (interior_effective_domain_point_of_real f
        (@fista_y E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L k)))

/-- At every positive FISTA iterate, the real composite objective is at least `FOpt`. -/
theorem fista_objective_gap_nonneg_of_one_le
    {n : ℕ} (hn : 1 ≤ n) :
    0 ≤
      ((f.toEReal + g)
        ((@fista_x E _ _ _ f g
          hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L) n)).toReal - FOpt := by
  have hxsucc_g :
      (@fista_x E _ _ _ f g
        hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L) n ∈ effective_domain g :=
    fista_positive_iterate_mem_effective_domain
      (hproblem := hproblem) (x0 := x0) (L := L) hn
  -- Feasible positive iterates inherit the global lower bound `FOpt`.
  exact sub_nonneg.mpr <|
    toReal_ge_FOpt_of_memEffectiveDomainG
      (hproblem := hproblem.toIsConvexCompositeSmoothMinimizationProblem) hxsucc_g

/-- The FISTA comparison point
`(1 / t_(n+1)) • xStar + (1 - 1 / t_(n+1)) • x^(n+1)` stays in `effective_domain g`. -/
theorem fista_combination_point_mem_effective_domain
    (hxStar : xStar ∈ XStar)
    (n : ℕ) :
    let θ : ℝ := 1 / (@fista_t E _ _ _ f g
      hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L) (n + 1)
    let w : E := θ • xStar + (1 - θ) • (@fista_x E _ _ _ f g
      hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L) (n + 1)
    w ∈ effective_domain g := by
  dsimp
  have hxStar_eff :
      xStar ∈ effective_domain g :=
    hproblem.toIsConvexCompositeSmoothMinimizationProblem.mem_effective_domain_g_of_mem_optimalSet
      hxStar
  have hxsucc_eff :
      (@fista_x E _ _ _ f g
        hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L) (n + 1) ∈ effective_domain g :=
    fista_positive_iterate_mem_effective_domain
      (hproblem := hproblem) (x0 := x0) (L := L)
      (show 1 ≤ n + 1 by exact Nat.succ_le_succ (Nat.zero_le n))
  have hθ_mem :
      (1 / (@fista_t E _ _ _ f g
        hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L) (n + 1) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    simpa only [@fista_t_eq_momentum_sequence E _ _ _ f g
      hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L] using mfistaOneDivMomentum_memIcc n
  -- Convexity of `g` keeps the comparison point inside `effective_domain g`.
  exact combo_mem_effective_domain_of_is_convex_function hproblem.g_convex
    hxStar_eff hxsucc_eff hθ_mem

/-- Convexity bounds the objective of the FISTA comparison point
by `(1 - 1 / t_(n+1)) v_(n+1) + FOpt` on the real layer. -/
private theorem fista_combination_objective_upper_bound_real
    (hxStar : xStar ∈ XStar)
    (n : ℕ) :
    let θ : ℝ := 1 / (@fista_t E _ _ _ f g
      hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L) (n + 1)
    let xNext := (@fista_x E _ _ _ f g
      hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L) (n + 1)
    let w : E := θ • xStar + (1 - θ) • xNext
    ((f.toEReal + g) w).toReal ≤
      (1 - θ) *
          (((f.toEReal + g) xNext).toReal - FOpt) +
        FOpt := by
  have hfinite {p : E} (hp : p ∈ effective_domain g) :
      (f.toEReal + g) p = ((f p + (g p).toReal : ℝ) : EReal) := by
    simpa only [Function.toEReal_apply, EReal.toReal_coe] using
      (IsConvexCompositeSmoothMinimizationProblem.add_apply_eq_coe_toReal_add_of_mem_effective_domain_g
        (hproblem := hproblem.toIsConvexCompositeSmoothMinimizationProblem) hp)
  dsimp
  let θ : ℝ := 1 / (@fista_t E _ _ _ f g
    hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L) (n + 1)
  let xNext := (@fista_x E _ _ _ f g
    hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L) (n + 1)
  let w : E := θ • xStar + (1 - θ) • xNext
  have hxStar_eff :
      xStar ∈ effective_domain g :=
    hproblem.toIsConvexCompositeSmoothMinimizationProblem.mem_effective_domain_g_of_mem_optimalSet
      hxStar
  have hxsucc_eff :
      xNext ∈ effective_domain g :=
    fista_positive_iterate_mem_effective_domain
      (hproblem := hproblem) (x0 := x0) (L := L)
      (show 1 ≤ n + 1 by exact Nat.succ_le_succ (Nat.zero_le n))
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := by
    simpa only [θ, @fista_t_eq_momentum_sequence E _ _ _ f g
      hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L] using mfistaOneDivMomentum_memIcc n
  have hθ_nonneg : 0 ≤ θ := hθ_mem.1
  have hθ_le_one : θ ≤ 1 := hθ_mem.2
  have hone_sub_nonneg : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_le_one
  have hw_eff : w ∈ effective_domain g := by
    -- Reuse the feasibility lemma at the exact comparison point.
    simpa [θ, w] using
      fista_combination_point_mem_effective_domain
        (hproblem := hproblem) (x0 := x0) (L := L) hxStar n
  have hw_obj :
      (f.toEReal + g) w =
        (((f w + (g w).toReal : ℝ)) : EReal) :=
    hfinite hw_eff
  have hxsucc_obj :
      (f.toEReal + g) xNext =
        (((f xNext +
            (g xNext).toReal : ℝ)) : EReal) :=
    hfinite hxsucc_eff
  have hxStar_obj :
      (f.toEReal + g) xStar =
        (((f xStar + (g xStar).toReal : ℝ)) : EReal) :=
    hfinite hxStar_eff
  have hxStar_value :
      (f.toEReal + g) xStar = (FOpt : EReal) :=
    IsConvexCompositeSmoothMinimizationProblem.objective_eq_optimalValue_of_mem_optimalSet
      (h := hproblem.toIsConvexCompositeSmoothMinimizationProblem)
      hxStar
  have hxStar_toReal :
      f xStar + (g xStar).toReal = FOpt := by
    have hxStar_value' :
        (((f xStar + (g xStar).toReal : ℝ)) : EReal) = (FOpt : EReal) := by
      simpa [hxStar_obj] using hxStar_value
    exact EReal.coe_eq_coe_iff.mp hxStar_value'
  have hxsucc_toReal :
      ((f.toEReal + g) xNext).toReal =
        f xNext +
          (g xNext).toReal := by
    rw [hxsucc_obj, EReal.toReal_coe]
  have hg_convexE :
      g w ≤
        (θ : EReal) * g xStar +
          ((1 - θ : ℝ) : EReal) * g xNext := by
    -- Jensen's inequality for `g` is read at the exact comparison point.
    simpa [w, θ, add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc] using
      ((@is_convex_function_iff_segment_ineq E _ _ g hproblem.g_proper).mp hproblem.g_convex)
        xStar hxStar_eff xNext hxsucc_eff hθ_mem
  have hg_convex :
      (g w).toReal ≤
        θ * (g xStar).toReal +
          (1 - θ) * (g xNext).toReal := by
    have hgw_val :
        g w = (((g w).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (mem_effective_domain.mp hw_eff).ne
        (hproblem.g_proper.ne_bot _)).symm
    have hgxStar_val :
        g xStar = (((g xStar).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (mem_effective_domain.mp hxStar_eff).ne
        (hproblem.g_proper.ne_bot _)).symm
    have hgxsucc_val :
        g xNext =
          (((g xNext).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (mem_effective_domain.mp hxsucc_eff).ne
        (hproblem.g_proper.ne_bot _)).symm
    have hg_convex' :
        (((g w).toReal : ℝ) : EReal) ≤
          (((θ * (g xStar).toReal +
              (1 - θ) * (g xNext).toReal : ℝ)) : EReal) := by
      rw [hgw_val, hgxStar_val, hgxsucc_val] at hg_convexE
      simpa [EReal.coe_add, EReal.coe_mul] using hg_convexE
    exact EReal.coe_le_coe_iff.mp hg_convex'
  have hf_convex :
      f w ≤
        θ * f xStar + (1 - θ) * f xNext := by
    -- Convexity of `f` gives the same Jensen bound on the smooth term.
    simpa [w, θ, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using
      hproblem.f_convex.2 (by simp) (by simp) hθ_nonneg hone_sub_nonneg (by nlinarith)
  have hw_toReal :
      ((f.toEReal + g) w).toReal = f w + (g w).toReal := by
    rw [hw_obj, EReal.toReal_coe]
  have hupper_real :
      ((f.toEReal + g) w).toReal ≤
        (1 - θ) *
            (((f.toEReal + g)
                xNext).toReal - FOpt) +
          FOpt := by
    -- Add the convex bounds for `f` and `g`, then substitute `F(xStar) = FOpt`.
    rw [hw_toReal, hxsucc_toReal]
    nlinarith [hf_convex, hg_convex, hxStar_toReal]
  exact hupper_real

/-- Under the sublinear stepsize rule, the first FISTA Lyapunov energy, with
objective-gap coefficient `(2 / L_0) * t_0^2`, is bounded by the squared initial distance
to an optimizer. -/
private theorem fista_initial_energy_bound
    (hrule : hproblem.SublinearRateStepsizeRule
      (@fista_y E _ _ _ f g
        hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L) L α)
    (hxStar : xStar ∈ XStar) :
    let vR : ℕ → ℝ :=
      fun n ↦ ((f.toEReal + g)
        ((@fista_x E _ _ _ f g
          hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L) n)).toReal - FOpt
    ‖fista_reference_residual hproblem x0 L xStar 1‖ ^ (2 : ℕ) +
        (2 / (L 0 : ℝ)) * (@fista_t E _ _ _ f g
          hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L) 0 ^ (2 : ℕ) * vR 1 ≤
      ‖x0 - xStar‖ ^ (2 : ℕ) := by
  dsimp
  let xOne := (@fista_x E _ _ _ f g
    hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L) 1
  have hL0_pos : 0 < (L 0 : ℝ) := PosReal.coe_pos (L 0)
  have hxStar_eff :
      xStar ∈ effective_domain g :=
    hproblem.toIsConvexCompositeSmoothMinimizationProblem.mem_effective_domain_g_of_mem_optimalSet
      hxStar
  have hxStar_value :
      (f.toEReal + g) xStar = (FOpt : EReal) :=
    IsConvexCompositeSmoothMinimizationProblem.objective_eq_optimalValue_of_mem_optimalSet
      (h := hproblem.toIsConvexCompositeSmoothMinimizationProblem)
      hxStar
  have hxStar_toReal :
      ((f.toEReal + g) xStar).toReal = FOpt := by
    rw [hxStar_value, EReal.toReal_coe]
  have haccepted0 :
      ((L 0 : ℝ) / 2) * ‖xStar - xOne‖ ^ (2 : ℕ) -
          ((L 0 : ℝ) / 2) * ‖xStar - x0‖ ^ (2 : ℕ) ≤
        FOpt - ((f.toEReal + g) xOne).toReal := by
    have haccept := hproblem.sublinearRateStepsizeRule_accepts hrule 0
    have hgap0 :=
      mfistaAcceptedProxGapReal (hproblem := hproblem)
        (xPoint := xStar) (yPoint := x0) (Lbar := L 0) hxStar_eff
        (by simpa only [fista_y_zero] using haccept)
    have hx1 : xOne =
        hproblem.proxPoint (L 0) (interior_effective_domain_point_of_real f x0) := by
      change (@fista_x E _ _ _ f g
        hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L) (0 + 1) = _
      simp only [fista_x_succ, fista_y_zero, IsFastProximalGradientProblem.proxPoint,
        interior_effective_domain_point_of_real]
    simpa only [← hx1, hxStar_toReal] using hgap0
  have hbase_x1 :
      ‖xOne - xStar‖ ^ (2 : ℕ) +
          (2 / (L 0 : ℝ)) *
            (((f.toEReal + g) xOne).toReal - FOpt) ≤
        ‖x0 - xStar‖ ^ (2 : ℕ) := by
    have hbase_scaled :
        ((L 0 : ℝ) / 2) *
            (‖xStar - xOne‖ ^ (2 : ℕ) +
              (2 / (L 0 : ℝ)) *
                (((f.toEReal + g)
                    xOne).toReal - FOpt)) ≤
          ((L 0 : ℝ) / 2) * ‖xStar - x0‖ ^ (2 : ℕ) := by
      have hbase_scaled' :
          ((L 0 : ℝ) / 2) * ‖xStar - xOne‖ ^ (2 : ℕ) +
              (((f.toEReal + g)
                  xOne).toReal - FOpt) ≤
            ((L 0 : ℝ) / 2) * ‖xStar - x0‖ ^ (2 : ℕ) := by
        -- Move the objective drop to the left side of the accepted prox-gap inequality.
        nlinarith [haccepted0]
      have hscale_eq :
          ((L 0 : ℝ) / 2) *
              (‖xStar - xOne‖ ^ (2 : ℕ) +
                (2 / (L 0 : ℝ)) *
                  (((f.toEReal + g)
                      xOne).toReal - FOpt)) =
            ((L 0 : ℝ) / 2) * ‖xStar - xOne‖ ^ (2 : ℕ) +
              (((f.toEReal + g)
                  xOne).toReal - FOpt) := by
        field_simp [hL0_pos.ne']
      rw [hscale_eq]
      exact hbase_scaled'
    have hcoef_pos : 0 < ((L 0 : ℝ) / 2) := by
      positivity
    have hbase_rev :
        ‖xStar - xOne‖ ^ (2 : ℕ) +
            (2 / (L 0 : ℝ)) *
              (((f.toEReal + g)
                  xOne).toReal - FOpt) ≤
          ‖xStar - x0‖ ^ (2 : ℕ) := by
      nlinarith [hbase_scaled, hcoef_pos]
    -- Replace the reversed norms by the source spelling used in the theorem statement.
    simpa [norm_sub_rev] using hbase_rev
  -- Collapse `u¹ = x¹ - xStar` and `t₀ = 1`.
  simpa [fista_reference_residual_one, fista_t_zero, norm_sub_rev] using hbase_x1

/-- The real objective difference from the comparison point to iterate `n + 2` is bounded
by the gap at `n + 1` weighted by `1 - 1 / t_(n+1)`, minus the gap at `n + 2`. -/
theorem fista_current_step_gap_upper_bound
    (hxStar : xStar ∈ XStar)
    (n : ℕ) :
    let xSeq := @fista_x E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L
    let vR : ℕ → ℝ :=
      fun m ↦ ((f.toEReal + g) (xSeq m)).toReal - FOpt
    let θ : ℝ := 1 / (@fista_t E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L) (n + 1)
    let w : E := θ • xStar + (1 - θ) • xSeq (n + 1)
    ((f.toEReal + g) w).toReal -
        ((f.toEReal + g) (xSeq (n + 2))).toReal ≤
      (1 - θ) * vR (n + 1) - vR (n + 2) := by
  intro xSeq
  dsimp
  let vR : ℕ → ℝ :=
    fun m ↦ ((f.toEReal + g) (xSeq m)).toReal - FOpt
  let θ : ℝ := 1 / (@fista_t E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L) (n + 1)
  let w : E := θ • xStar + (1 - θ) • xSeq (n + 1)
  have hw_upper :
      ((f.toEReal + g) w).toReal ≤
        (1 - θ) * vR (n + 1) + FOpt := by
    -- First bound the comparison-point objective by convexity at the exact point.
    simpa [vR, θ, w] using
      (fista_combination_objective_upper_bound_real
        (hproblem := hproblem) (x0 := x0) (L := L) (xStar := xStar) hxStar n)
  -- Then rewrite the terminal objective through the shifted real gap `vR (n + 2)`.
  dsimp [vR] at hw_upper ⊢
  linarith

/-- The FISTA extrapolation formula identifies the pre-step vector with the previous
Lyapunov residual. -/
theorem fista_prestep_vector_eq_previous_residual
    (n : ℕ) :
    let xSeq := @fista_x E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L
    let tSeq := @fista_t E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L
    tSeq (n + 1) • (@fista_y E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L) (n + 1) -
        (xStar + (tSeq (n + 1) - 1) •
          xSeq (n + 1)) =
      fista_reference_residual hproblem x0 L xStar (n + 1) := by
  intro xSeq tSeq
  have ht_one_le : (1 : ℝ) ≤ tSeq (n + 1) := by
    have hone_le_half :
        (1 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) + 2) / 2 := by
      have hn1_nonneg :
          (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ)) := by
        exact_mod_cast Nat.zero_le (n + 1)
      nlinarith
    exact le_trans hone_le_half
      (@fista_t_lower_bound E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L (n + 1))
  have ht_pos : 0 < tSeq (n + 1) := by
    exact lt_of_lt_of_le zero_lt_one ht_one_le
  have hmul_x :
      tSeq (n + 1) *
          ((tSeq n - 1) / tSeq (n + 1)) =
        tSeq n - 1 := by
    field_simp [ht_pos.ne']
  have hy_succ :
      (@fista_y E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L) (n + 1) =
        xSeq (n + 1) +
          ((tSeq n - 1) / tSeq (n + 1)) •
            (xSeq (n + 1) - xSeq n) := by
    exact @fista_y_succ E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L n
  -- Substitute the extrapolation formula and collect the iterate coefficients.
  rw [hy_succ]
  simp_rw [smul_add, smul_sub, smul_smul]
  rw [hmul_x]
  change _ = tSeq n • xSeq (n + 1) - (xStar + (tSeq n - 1) • xSeq n)
  simp_rw [sub_eq_add_neg]
  module

/-- The accepted step bounds the new Lyapunov energy by the previous energy when both
gap terms are weighted using the newly accepted curvature. -/
theorem fista_accepted_step_energy_balance
    (hrule : hproblem.SublinearRateStepsizeRule
      (@fista_y E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L) L α)
    (hxStar : xStar ∈ XStar)
    (n : ℕ) :
    let xSeq := @fista_x E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L
    let tSeq := @fista_t E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L
    let vR : ℕ → ℝ :=
      fun m ↦ ((f.toEReal + g) (xSeq m)).toReal - FOpt
    ‖fista_reference_residual hproblem x0 L xStar (n + 2)‖ ^ (2 : ℕ) +
        (2 / (L (n + 1) : ℝ)) *
          tSeq (n + 1) ^ (2 : ℕ) * vR (n + 2) ≤
      ‖fista_reference_residual hproblem x0 L xStar (n + 1)‖ ^ (2 : ℕ) +
        (2 / (L (n + 1) : ℝ)) *
          tSeq n ^ (2 : ℕ) * vR (n + 1) := by
  intro xSeq tSeq
  let ySeq := @fista_y E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L
  dsimp
  let vR : ℕ → ℝ :=
    fun m ↦ ((f.toEReal + g) (xSeq m)).toReal - FOpt
  let t : ℝ := tSeq (n + 1)
  let θ : ℝ := 1 / t
  let w : E := θ • xStar + (1 - θ) • xSeq (n + 1)
  have hL_pos : 0 < (L (n + 1) : ℝ) := PosReal.coe_pos (L (n + 1))
  have ht_one_le : (1 : ℝ) ≤ t := by
    have hone_le_half :
        (1 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) + 2) / 2 := by
      have hn1_nonneg :
          (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ)) := by
        exact_mod_cast Nat.zero_le (n + 1)
      nlinarith
    exact le_trans hone_le_half
      (@fista_t_lower_bound E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L (n + 1))
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_one_le
  have hw_eff :
      w ∈ effective_domain g := by
    -- The accepted prox-gap is applied at the same comparison point.
    simpa [t, θ, w] using
      (fista_combination_point_mem_effective_domain
        (hproblem := hproblem) (x0 := x0) (L := L) (xStar := xStar) hxStar n)
  have hprox :
      ((L (n + 1) : ℝ) / 2) * ‖w - xSeq (n + 2)‖ ^ (2 : ℕ) -
          ((L (n + 1) : ℝ) / 2) * ‖w - ySeq (n + 1)‖ ^ (2 : ℕ) ≤
        ((f.toEReal + g) w).toReal -
          ((f.toEReal + g) (xSeq (n + 2))).toReal := by
    -- Read the accepted prox-gap on the real layer at step `n + 1`.
    have hxNext : xSeq (n + 2) =
        hproblem.proxPoint (L (n + 1)) (ySeq (n + 1)) :=
      @fista_x_succ E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L (n + 1)
    have hy :
        (↑(interior_effective_domain_point_of_real f (ySeq (n + 1))) : E) =
          ySeq (n + 1) := rfl
    simpa only [hxNext, hy] using
      (mfistaAcceptedProxGapReal
        (hproblem := hproblem)
        (xPoint := w)
        (yPoint := ySeq (n + 1))
        (Lbar := L (n + 1))
        hw_eff
        (hproblem.sublinearRateStepsizeRule_accepts hrule (n + 1)))
  have hobj :
      ((f.toEReal + g) w).toReal -
          ((f.toEReal + g) (xSeq (n + 2))).toReal ≤
        (1 - θ) * vR (n + 1) - vR (n + 2) := by
    -- The current-step objective side is already packaged in the normal form.
    simpa [vR, t, θ, w] using
      (fista_current_step_gap_upper_bound
        (hproblem := hproblem) (x0 := x0) (L := L) (xStar := xStar) hxStar n)
  have hraw :
      ((L (n + 1) : ℝ) / 2) * ‖w - xSeq (n + 2)‖ ^ (2 : ℕ) -
          ((L (n + 1) : ℝ) / 2) * ‖w - ySeq (n + 1)‖ ^ (2 : ℕ) ≤
        (1 - θ) * vR (n + 1) - vR (n + 2) := by
    -- Compose the accepted prox-gap with the current-step objective estimate.
    exact le_trans hprox hobj
  have hscaled :
      t ^ (2 : ℕ) *
          (((L (n + 1) : ℝ) / 2) * ‖w - xSeq (n + 2)‖ ^ (2 : ℕ) -
            ((L (n + 1) : ℝ) / 2) * ‖w - ySeq (n + 1)‖ ^ (2 : ℕ)) ≤
        t ^ (2 : ℕ) * ((1 - θ) * vR (n + 1) - vR (n + 2)) := by
    -- Scale the whole inequality by `t_(n+1)^2`, matching the Lyapunov normalization.
    exact mul_le_mul_of_nonneg_left hraw (by positivity)
  have hw_scaled :
      t • w = xStar + (t - 1) • xSeq (n + 1) := by
    have htθ : t * θ = 1 := by
      dsimp [θ]
      field_simp [ht_pos.ne']
    have ht_one_sub : t * (1 - θ) = t - 1 := by
      dsimp [θ]
      field_simp [ht_pos.ne']
    -- Rewrite the scaled comparison point into the exact affine surface.
    calc
      t • w = t • (θ • xStar + (1 - θ) • xSeq (n + 1)) := by rfl
      _ = (t * θ) • xStar + (t * (1 - θ)) • xSeq (n + 1) := by
        simp [smul_add, smul_smul]
      _ = xStar + (t - 1) • xSeq (n + 1) := by
        rw [htθ, ht_one_sub, one_smul]
  have hpost_vector :
      t • (w - xSeq (n + 2)) =
        -fista_reference_residual hproblem x0 L xStar (n + 2) := by
    -- The post-step vector is exactly the next residual, up to sign.
    calc
      t • (w - xSeq (n + 2)) =
          t • w - t • xSeq (n + 2) := by
        simp [smul_sub]
      _ = (xStar + (t - 1) • xSeq (n + 1)) -
            t • xSeq (n + 2) := by
        rw [hw_scaled]
      _ = -(t • xSeq (n + 2) -
            (xStar + (t - 1) • xSeq (n + 1))) := by
        abel
      _ = -fista_reference_residual hproblem x0 L xStar (n + 2) := by
        have hindex : n + 2 = (n + 1) + 1 := rfl
        simpa only [hindex] using
          (show -(t • xSeq ((n + 1) + 1) - (xStar + (t - 1) • xSeq (n + 1))) =
            -fista_reference_residual hproblem x0 L xStar ((n + 1) + 1) from rfl)
  have hpre_vector :
      t • (w - ySeq (n + 1)) =
        -fista_reference_residual hproblem x0 L xStar (n + 1) := by
    -- The pre-step vector collapses to the previous residual via the FISTA extrapolation rule.
    calc
      t • (w - ySeq (n + 1)) =
          t • w - t • ySeq (n + 1) := by
        simp [smul_sub]
      _ = (xStar + (t - 1) • xSeq (n + 1)) -
            t • ySeq (n + 1) := by
        rw [hw_scaled]
      _ = -(t • ySeq (n + 1) -
            (xStar + (t - 1) • xSeq (n + 1))) := by
        abel
      _ = -fista_reference_residual hproblem x0 L xStar (n + 1) := by
        simpa using congrArg (fun v : E ↦ -v)
          (fista_prestep_vector_eq_previous_residual
            (hproblem := hproblem) (x0 := x0) (L := L) (xStar := xStar) n)
  have hpost :
      t ^ (2 : ℕ) * ‖w - xSeq (n + 2)‖ ^ (2 : ℕ) =
        ‖fista_reference_residual hproblem x0 L xStar (n + 2)‖ ^ (2 : ℕ) := by
    -- Rewrite the post-step norm into the residual norm at index `n + 2`.
    calc
      t ^ (2 : ℕ) * ‖w - xSeq (n + 2)‖ ^ (2 : ℕ) =
          ‖t • (w - xSeq (n + 2))‖ ^ (2 : ℕ) := by
        rw [norm_smul]
        have ht_norm : ‖t‖ = t := Real.norm_of_nonneg (le_of_lt ht_pos)
        rw [ht_norm]
        ring
      _ = ‖fista_reference_residual hproblem x0 L xStar (n + 2)‖ ^ (2 : ℕ) := by
        rw [hpost_vector]
        simp
  have hpre :
      t ^ (2 : ℕ) * ‖w - ySeq (n + 1)‖ ^ (2 : ℕ) =
        ‖fista_reference_residual hproblem x0 L xStar (n + 1)‖ ^ (2 : ℕ) := by
    -- Rewrite the pre-step norm into the previous residual norm.
    calc
      t ^ (2 : ℕ) * ‖w - ySeq (n + 1)‖ ^ (2 : ℕ) =
          ‖t • (w - ySeq (n + 1))‖ ^ (2 : ℕ) := by
        rw [norm_smul]
        have ht_norm : ‖t‖ = t := Real.norm_of_nonneg (le_of_lt ht_pos)
        rw [ht_norm]
        ring
      _ = ‖fista_reference_residual hproblem x0 L xStar (n + 1)‖ ^ (2 : ℕ) := by
        rw [hpre_vector]
        simp
  have hcoef_gap :
      t ^ (2 : ℕ) * (1 - θ) = tSeq n ^ (2 : ℕ) := by
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    -- Normalize the scalar coefficient `t_(n+1)^2 (1 - 1 / t_(n+1))`.
    calc
      t ^ (2 : ℕ) * (1 - θ) = t ^ (2 : ℕ) - t := by
        dsimp [θ]
        field_simp [pow_two, ht_ne]
      _ = tSeq n ^ (2 : ℕ) := by
        simpa only [t, tSeq, @fista_t_eq_momentum_sequence E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L] using
          (mfistaMomentum_sq_sub_eq_prev_sq n)
  have hscaled' :
      ((L (n + 1) : ℝ) / 2) *
          (t ^ (2 : ℕ) * ‖w - xSeq (n + 2)‖ ^ (2 : ℕ)) -
          ((L (n + 1) : ℝ) / 2) *
            (t ^ (2 : ℕ) * ‖w - ySeq (n + 1)‖ ^ (2 : ℕ)) ≤
        (t ^ (2 : ℕ) * (1 - θ)) * vR (n + 1) -
          t ^ (2 : ℕ) * vR (n + 2) := by
    -- Expand the scaled inequality so the norm and scalar transports can be rewritten separately.
    simpa [sub_eq_add_neg, mul_add, add_mul, mul_sub, sub_mul,
      mul_assoc, mul_left_comm, mul_comm] using hscaled
  have hrewritten :
      ((L (n + 1) : ℝ) / 2) *
          ‖fista_reference_residual hproblem x0 L xStar (n + 2)‖ ^ (2 : ℕ) -
          ((L (n + 1) : ℝ) / 2) *
            ‖fista_reference_residual hproblem x0 L xStar (n + 1)‖ ^ (2 : ℕ) ≤
        tSeq n ^ (2 : ℕ) * vR (n + 1) -
          tSeq (n + 1) ^ (2 : ℕ) * vR (n + 2) := by
    -- Express the scaled balance in terms of the residuals and momenta.
    have hrewritten' := hscaled'
    rw [hpost, hpre, hcoef_gap] at hrewritten'
    simpa [t] using hrewritten'
  have hbalance_scaled :
      ((L (n + 1) : ℝ) / 2) *
          (‖fista_reference_residual hproblem x0 L xStar (n + 2)‖ ^ (2 : ℕ) +
            (2 / (L (n + 1) : ℝ)) *
              tSeq (n + 1) ^ (2 : ℕ) * vR (n + 2)) ≤
        ((L (n + 1) : ℝ) / 2) *
          (‖fista_reference_residual hproblem x0 L xStar (n + 1)‖ ^ (2 : ℕ) +
            (2 / (L (n + 1) : ℝ)) *
              tSeq n ^ (2 : ℕ) * vR (n + 1)) := by
    have hleft_eq :
        ((L (n + 1) : ℝ) / 2) *
            (‖fista_reference_residual hproblem x0 L xStar (n + 2)‖ ^ (2 : ℕ) +
              (2 / (L (n + 1) : ℝ)) *
                tSeq (n + 1) ^ (2 : ℕ) * vR (n + 2)) =
          ((L (n + 1) : ℝ) / 2) *
              ‖fista_reference_residual hproblem x0 L xStar (n + 2)‖ ^ (2 : ℕ) +
            tSeq (n + 1) ^ (2 : ℕ) * vR (n + 2) := by
      field_simp [hL_pos.ne']
    have hright_eq :
        ((L (n + 1) : ℝ) / 2) *
            (‖fista_reference_residual hproblem x0 L xStar (n + 1)‖ ^ (2 : ℕ) +
              (2 / (L (n + 1) : ℝ)) *
                tSeq n ^ (2 : ℕ) * vR (n + 1)) =
          ((L (n + 1) : ℝ) / 2) *
              ‖fista_reference_residual hproblem x0 L xStar (n + 1)‖ ^ (2 : ℕ) +
            tSeq n ^ (2 : ℕ) * vR (n + 1) := by
      field_simp [hL_pos.ne']
    rw [hleft_eq, hright_eq]
    nlinarith [hrewritten]
  have hcoef_pos : 0 < ((L (n + 1) : ℝ) / 2) := by
    positivity
  -- Divide the balance by `L_(n+1) / 2` to recover the shared-denominator energy step.
  exact le_of_mul_le_mul_left hbalance_scaled hcoef_pos

/-- Under the constant-or-B3 curvature rule, the FISTA Lyapunov energy is nonincreasing
when each gap term is weighted using its own curvature. -/
theorem fista_energy_step
    (hrule : hproblem.SublinearRateStepsizeRule
      (@fista_y E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L) L α)
    (hxStar : xStar ∈ XStar)
    (n : ℕ) :
    let tSeq := @fista_t E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L
    let vR : ℕ → ℝ :=
      fun m ↦ ((f.toEReal + g)
        ((@fista_x E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L) m)).toReal - FOpt
    let ER : ℕ → ℝ :=
      fun m ↦
        ‖fista_reference_residual hproblem x0 L xStar (m + 1)‖ ^ (2 : ℕ) +
          (2 / (L m : ℝ)) * tSeq m ^ (2 : ℕ) * vR (m + 1)
    ER (n + 1) ≤ ER n := by
  intro tSeq
  dsimp
  let vR : ℕ → ℝ :=
    fun m ↦ ((f.toEReal + g)
      ((@fista_x E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L) m)).toReal - FOpt
  let ER : ℕ → ℝ :=
    fun m ↦
      ‖fista_reference_residual hproblem x0 L xStar (m + 1)‖ ^ (2 : ℕ) +
        (2 / (L m : ℝ)) * tSeq m ^ (2 : ℕ) * vR (m + 1)
  have hbalance :
      ‖fista_reference_residual hproblem x0 L xStar (n + 2)‖ ^ (2 : ℕ) +
          (2 / (L (n + 1) : ℝ)) *
            tSeq (n + 1) ^ (2 : ℕ) * vR (n + 2) ≤
        ‖fista_reference_residual hproblem x0 L xStar (n + 1)‖ ^ (2 : ℕ) +
          (2 / (L (n + 1) : ℝ)) *
            tSeq n ^ (2 : ℕ) * vR (n + 1) := by
    -- Start from the raw shared-denominator Lyapunov balance.
    simpa [vR] using
      (fista_accepted_step_energy_balance
        (hproblem := hproblem) (x0 := x0) (L := L) (α := α)
        (xStar := xStar) hrule hxStar n)
  have hstepsize_mono :
      (L n : ℝ) ≤ (L (n + 1) : ℝ) :=
    (mfistaStepsizeControl hrule).1 n
  have hgap_nonneg :
      0 ≤ vR (n + 1) := by
    have hgap_nonneg :=
      fista_objective_gap_nonneg_of_one_le
        (hproblem := hproblem) (x0 := x0) (L := L)
        (n := n + 1)
        (show 1 ≤ n + 1 by exact Nat.succ_le_succ (Nat.zero_le n))
    simpa [vR] using hgap_nonneg
  have htransport :
      (2 / (L (n + 1) : ℝ)) * tSeq n ^ (2 : ℕ) * vR (n + 1) ≤
        (2 / (L n : ℝ)) * tSeq n ^ (2 : ℕ) * vR (n + 1) := by
    have hLn_pos : 0 < (L n : ℝ) := PosReal.coe_pos (L n)
    have hrecip :
        2 / (L (n + 1) : ℝ) ≤ 2 / (L n : ℝ) := by
      have hone_div :
          1 / (L (n + 1) : ℝ) ≤ 1 / (L n : ℝ) := by
        exact one_div_le_one_div_of_le hLn_pos hstepsize_mono
      have htwo_mul :
          (2 : ℝ) * (1 / (L (n + 1) : ℝ)) ≤
            (2 : ℝ) * (1 / (L n : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hone_div (by positivity)
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using htwo_mul
    have hterm_nonneg :
        0 ≤ tSeq n ^ (2 : ℕ) * vR (n + 1) := by
      exact mul_nonneg (by positivity) hgap_nonneg
    -- Only the right-hand denominator changes when transporting the energy from `L_(n+1)` to
    -- `L_n`.
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hrecip hterm_nonneg
  have hfinal :
      ER (n + 1) ≤
        ‖fista_reference_residual hproblem x0 L xStar (n + 1)‖ ^ (2 : ℕ) +
          (2 / (L n : ℝ)) * tSeq n ^ (2 : ℕ) * vR (n + 1) := by
    -- Compose the raw balance with the one-line denominator transport.
    nlinarith [hbalance, htransport]
  simpa [ER] using! hfinal

/-- For a fast proximal-gradient problem and the constant-or-B3 curvature rule with factor
`α`, the FISTA objective gap at each `k ≥ 1` is at most
`2 * α * Lf * ‖x0 - xStar‖^2 / (k + 1)^2` for any optimizer `xStar`. -/
theorem fista_objective_gap_le_two_alpha_Lf_dist_sq_div_sq
    (hrule : hproblem.SublinearRateStepsizeRule
      (@fista_y E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L) L α)
    (hxStar : xStar ∈ XStar) (k : ℕ) (hk : 1 ≤ k) :
    (f.toEReal + g)
        ((@fista_x E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L) k) - (FOpt : EReal) ≤
      (((2 * α * (Lf : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ)) / (k + 1 : ℝ) ^ (2 : ℕ) : ℝ) : EReal) := by
  let xSeq := @fista_x E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L
  let tSeq := @fista_t E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hk
  let vR : ℕ → ℝ :=
    fun n ↦ ((f.toEReal + g) (xSeq n)).toReal - FOpt
  let ER : ℕ → ℝ :=
    fun n ↦
      ‖fista_reference_residual hproblem x0 L xStar (n + 1)‖ ^ (2 : ℕ) +
        (2 / (L n : ℝ)) * tSeq n ^ (2 : ℕ) * vR (n + 1)
  have henergy_le_zero : ∀ n, ER n ≤ ER 0 := by
    intro n
    induction n with
    | zero =>
        exact le_rfl
    | succ n ihn =>
        -- Iterate the one-step Lyapunov contraction from `ER n` back to the initial energy.
        exact le_trans
          (by
            simpa [ER, vR] using
              (fista_energy_step
                (hproblem := hproblem) (x0 := x0) (L := L) (α := α)
                (xStar := xStar) hrule hxStar n))
          ihn
  have hinitial :
      ER 0 ≤ ‖x0 - xStar‖ ^ (2 : ℕ) := by
    -- The first Lyapunov energy is already bounded by the starting distance to the optimizer.
    change ‖fista_reference_residual hproblem x0 L xStar 1‖ ^ (2 : ℕ) +
        (2 / (L 0 : ℝ)) * tSeq 0 ^ (2 : ℕ) * vR 1 ≤ ‖x0 - xStar‖ ^ (2 : ℕ)
    exact
      (fista_initial_energy_bound
        (hproblem := hproblem) (x0 := x0) (L := L) (α := α) (xStar := xStar)
        hrule hxStar)
  have henergyK :
      ER K ≤ ‖x0 - xStar‖ ^ (2 : ℕ) := by
    exact le_trans (henergy_le_zero K) hinitial
  have hgap_term :
      (2 / (L K : ℝ)) * tSeq K ^ (2 : ℕ) * vR (K + 1) ≤
        ‖x0 - xStar‖ ^ (2 : ℕ) := by
    have hdrop :
        (2 / (L K : ℝ)) * tSeq K ^ (2 : ℕ) * vR (K + 1) ≤ ER K := by
      -- Drop the nonnegative residual norm from the Lyapunov energy.
      dsimp [ER]
      have hres_nonneg :
          0 ≤ ‖fista_reference_residual hproblem x0 L xStar (K + 1)‖ ^ (2 : ℕ) := by
        positivity
      nlinarith
    exact le_trans hdrop henergyK
  have hstepsize_cap : (L K : ℝ) ≤ α * (Lf : ℝ) :=
    (mfistaStepsizeControl hrule).2 K
  have hvR_nonneg : 0 ≤ vR (K + 1) := by
    -- The final real objective gap is nonnegative on positive iterates.
    have hvR_nonneg :=
      fista_objective_gap_nonneg_of_one_le
        (hproblem := hproblem) (x0 := x0) (L := L)
        (n := K + 1)
        (show 1 ≤ K + 1 by exact Nat.succ_le_succ (Nat.zero_le K))
    simpa [vR] using hvR_nonneg
  have hscaled_gap :
      2 * tSeq K ^ (2 : ℕ) * vR (K + 1) ≤
        α * (Lf : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ) := by
    have hmul :
        (L K : ℝ) *
            ((2 / (L K : ℝ)) * tSeq K ^ (2 : ℕ) * vR (K + 1)) ≤
          (L K : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ) := by
      exact mul_le_mul_of_nonneg_left hgap_term (le_of_lt (PosReal.coe_pos (L K)))
    have hmul' :
        2 * tSeq K ^ (2 : ℕ) * vR (K + 1) ≤
          (L K : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ) := by
      -- Clear the positive denominator `L_K` from the gap estimate.
      have hLK_pos : 0 < (L K : ℝ) := PosReal.coe_pos (L K)
      have hmul' := hmul
      field_simp [hLK_pos.ne'] at hmul'
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmul'
    exact le_trans hmul' <|
      mul_le_mul_of_nonneg_right hstepsize_cap (by positivity)
  have hmomentum_sq :
      ((K : ℝ) + 2) ^ (2 : ℕ) ≤ 4 * tSeq K ^ (2 : ℕ) := by
    simpa only [tSeq, @fista_t_eq_momentum_sequence E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 L] using
      (fista_momentum_sequence_sq_lower_bound K)
  have hscaled_final :
      ((K : ℝ) + 2) ^ (2 : ℕ) * vR (K + 1) ≤
        2 * α * (Lf : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ) := by
    have hleft :
        ((K : ℝ) + 2) ^ (2 : ℕ) * vR (K + 1) ≤
          (4 * tSeq K ^ (2 : ℕ)) * vR (K + 1) := by
      exact mul_le_mul_of_nonneg_right hmomentum_sq hvR_nonneg
    have hright :
        (4 * tSeq K ^ (2 : ℕ)) * vR (K + 1) ≤
          2 * α * (Lf : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ) := by
      nlinarith [hscaled_gap]
    exact le_trans hleft hright
  have hk_den_pos :
      0 < ((K : ℝ) + 2) ^ (2 : ℕ) := by
    positivity
  have hreal :
      vR (K + 1) ≤
        (2 * α * (Lf : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
          ((K : ℝ) + 2) ^ (2 : ℕ) := by
    -- Divide the scaled estimate by the positive factor `((K : ℝ) + 2)^2`.
    exact (le_div_iff₀ hk_den_pos).2 <| by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hscaled_final
  have hreal_succ :
      vR (K + 1) ≤
        (2 * α * (Lf : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
          ((K : ℝ) + (1 + 1)) ^ (2 : ℕ) := by
    convert hreal using 1
    ring_nf
  have hK_eff :
      xSeq (K + 1) ∈ effective_domain g :=
    fista_positive_iterate_mem_effective_domain
      (hproblem := hproblem) (x0 := x0) (L := L)
      (n := K + 1)
      (show 1 ≤ K + 1 by exact Nat.succ_le_succ (Nat.zero_le K))
  have hgap_eq :
      (((((f.toEReal + g) (xSeq (K + 1))).toReal - FOpt : ℝ)) : EReal) =
        (f.toEReal + g) (xSeq (K + 1)) - (FOpt : EReal) :=
    objectiveMinusFOpt_eq_coe_sub_toReal_of_memEffectiveDomainG
      (hproblem := hproblem.toIsConvexCompositeSmoothMinimizationProblem) hK_eff
  have hgap_eq_succ :
      (((((f.toEReal + g) (xSeq (1 + K))).toReal - FOpt : ℝ)) : EReal) =
        (f.toEReal + g)
            (xSeq (1 + K)) - (FOpt : EReal) := by
    simpa [Nat.add_comm] using hgap_eq
  -- Convert the final real estimate back to the public `EReal` objective-gap statement.
  change (f.toEReal + g) (xSeq (1 + K)) - (FOpt : EReal) ≤ _
  rw [← hgap_eq_succ]
  simpa [vR, Nat.add_comm, Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm,
    mul_assoc, mul_left_comm, mul_comm] using
    (EReal.coe_le_coe_iff.mpr hreal_succ)

end

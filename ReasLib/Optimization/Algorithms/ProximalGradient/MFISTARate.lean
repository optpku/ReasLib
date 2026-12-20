/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ProximalGradient.MFISTA
import ReasLib.Optimization.Algorithms.ProximalGradient.ERealDescent

/-!
# Objective-gap rate for monotone FISTA

Monotone FISTA chooses an iterate with objective no higher than the
trial proximal point. The convergence proof combines that comparison
with the accepted quadratic model to control an energy consisting
of a squared residual norm and the objective gap weighted by
`2 tₖ² / Lₖ`.

Constant curvature and B3 backtracking both yield an inverse-square
objective-gap bound, with the coefficient determined by the initial
distance to a minimizer and the curvature bound.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

public section

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f : E → ℝ} {g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
variable [hproblem : IsFastProximalGradientProblem f g XStar FOpt Lf]
variable {x y z : ℕ → E} {L : ℕ → PosReal} {α : ℝ} {xStar : E}

/-- Every positive MFISTA iterate has finite `g`-value because its
objective is bounded above by the finite prox-point objective. -/
lemma mfistaPositiveIterate_memEffectiveDomainG
    (htraj : hproblem.IsMfistaTrajectory x y z L)
    (n : ℕ) :
    x (n + 1) ∈ effective_domain g := by
  have hfinite {p : E} (hp : p ∈ effective_domain g) :
      (f.toEReal + g) p = ((f p + (g p).toReal : ℝ) : EReal) := by
    simpa only [Function.toEReal_apply, EReal.toReal_coe] using
      (IsConvexCompositeSmoothMinimizationProblem.add_apply_eq_coe_toReal_add_of_mem_effective_domain_g
        (hproblem := hproblem.toIsConvexCompositeSmoothMinimizationProblem) hp)
  have hz :
      z n ∈ effective_domain g := by
    -- Each prox-point `z n` is finite for `g` by the proximal-gradient domain law.
    simpa [@is_mfista_trajectory.z_eq E _ _ _ f g
        hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x y z L htraj n] using
      (@prox_grad_operator_mem_effective_domain_g E _ _ _ f.toEReal g
        hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ (L n)
        (interior_effective_domain_point_of_real f (y n)))
  have hz_obj_ne_top :
      (f.toEReal + g) (z n) ≠ ⊤ := by
    -- Finite prox-point objectives are real coercions, hence cannot be `⊤`.
    rw [hfinite hz]
    exact EReal.coe_ne_top _
  have hx_obj_ne_top :
      (f.toEReal + g) (x (n + 1)) ≠ ⊤ := by
    -- Monotonicity of MFISTA transfers finite objective values from `z n` to `x (n + 1)`.
    intro hx_top
    have hchoose :
        (f.toEReal + g) (x (n + 1)) ≤
          (f.toEReal + g) (z n) :=
      @is_mfista_trajectory_x_next_objective_le_prox E _ _ _ f g
        hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x y z L htraj n
    rw [hx_top] at hchoose
    exact hz_obj_ne_top (top_le_iff.mp hchoose)
  have hg_top :
      g (x (n + 1)) ≠ ⊤ := by
    -- If `g (x (n + 1)) = ⊤`, then the composite objective would also be `⊤`.
    intro hg_top
    have hobj_top :
        (f.toEReal + g) (x (n + 1)) = ⊤ := by
      rw [Pi.add_apply, Function.toEReal, hg_top]
      simp
    exact hx_obj_ne_top hobj_top
  exact mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hg_top)

/-- Every positive MFISTA objective gap is nonnegative on the real
layer. -/
lemma mfistaPositiveIterateGapNonneg
    (htraj : hproblem.IsMfistaTrajectory x y z L)
    (n : ℕ) :
    0 ≤ ((f.toEReal + g) (x (n + 1))).toReal - FOpt := by
  have hxsucc :
      x (n + 1) ∈ effective_domain g :=
    mfistaPositiveIterate_memEffectiveDomainG (hproblem := hproblem) htraj n
  -- Finite feasible objective values are bounded below by the optimal value.
  exact sub_nonneg.mpr <|
    toReal_ge_FOpt_of_memEffectiveDomainG
      (hproblem := hproblem.toIsConvexCompositeSmoothMinimizationProblem) hxsucc

/-- The MFISTA comparison point
`(1 / t_(n+1)) • xStar + (1 - 1 / t_(n+1)) • x^(n+1)` stays in `effective_domain g`. -/
lemma mfistaCombinationPoint_memEffectiveDomain
    (htraj : hproblem.IsMfistaTrajectory x y z L)
    (hxStar : xStar ∈ XStar)
    (n : ℕ) :
    let θ : ℝ := 1 / fista_momentum_sequence (n + 1)
    let w : E := θ • xStar + (1 - θ) • x (n + 1)
    w ∈ effective_domain g := by
  dsimp
  have hxStar_eff :
      xStar ∈ effective_domain g :=
    IsConvexCompositeSmoothMinimizationProblem.mem_effective_domain_g_of_mem_optimalSet
      hproblem.toIsConvexCompositeSmoothMinimizationProblem hxStar
  have hxsucc_eff :
      x (n + 1) ∈ effective_domain g :=
    mfistaPositiveIterate_memEffectiveDomainG (hproblem := hproblem) htraj n
  have hθ_mem :
      (1 / fista_momentum_sequence (n + 1) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    simpa using mfistaOneDivMomentum_memIcc n
  -- Convexity of `g` keeps the comparison point inside the effective domain.
  exact combo_mem_effective_domain_of_is_convex_function hproblem.g_convex
    hxStar_eff hxsucc_eff hθ_mem

/-- Convexity bounds the objective of the comparison point by
`(1 - 1 / t_(n+1)) v_(n+1) + FOpt` on the real layer. -/
lemma mfistaCombinationObjectiveUpperBoundReal
    (htraj : hproblem.IsMfistaTrajectory x y z L)
    (hxStar : xStar ∈ XStar)
    (n : ℕ) :
    let θ : ℝ := 1 / fista_momentum_sequence (n + 1)
    let w : E := θ • xStar + (1 - θ) • x (n + 1)
    ((f.toEReal + g) w).toReal ≤
      (1 - θ) *
          (((f.toEReal + g) (x (n + 1))).toReal - FOpt) +
        FOpt := by
  have hfinite {p : E} (hp : p ∈ effective_domain g) :
      (f.toEReal + g) p = ((f p + (g p).toReal : ℝ) : EReal) := by
    simpa only [Function.toEReal_apply, EReal.toReal_coe] using
      (IsConvexCompositeSmoothMinimizationProblem.add_apply_eq_coe_toReal_add_of_mem_effective_domain_g
        (hproblem := hproblem.toIsConvexCompositeSmoothMinimizationProblem) hp)
  dsimp
  let θ : ℝ := 1 / fista_momentum_sequence (n + 1)
  let w : E := θ • xStar + (1 - θ) • x (n + 1)
  have hxStar_eff :
      xStar ∈ effective_domain g :=
    IsConvexCompositeSmoothMinimizationProblem.mem_effective_domain_g_of_mem_optimalSet
      hproblem.toIsConvexCompositeSmoothMinimizationProblem hxStar
  have hxsucc_eff :
      x (n + 1) ∈ effective_domain g :=
    mfistaPositiveIterate_memEffectiveDomainG (hproblem := hproblem) htraj n
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [θ] using mfistaOneDivMomentum_memIcc n
  have hθ_nonneg : 0 ≤ θ := hθ_mem.1
  have hθ_le_one : θ ≤ 1 := hθ_mem.2
  have hone_sub_nonneg : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_le_one
  have hw_eff : w ∈ effective_domain g := by
    -- Reuse the feasibility lemma at the exact comparison point.
    simpa [θ, w] using
      mfistaCombinationPoint_memEffectiveDomain
        (hproblem := hproblem) (htraj := htraj) (hxStar := hxStar) n
  have hw_obj :
      (f.toEReal + g) w =
        (((f w + (g w).toReal : ℝ)) : EReal) :=
    hfinite hw_eff
  have hxsucc_obj :
      (f.toEReal + g) (x (n + 1)) =
        (((f (x (n + 1)) + (g (x (n + 1))).toReal : ℝ)) : EReal) :=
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
      ((f.toEReal + g) (x (n + 1))).toReal =
        f (x (n + 1)) + (g (x (n + 1))).toReal := by
    rw [hxsucc_obj, EReal.toReal_coe]
  have hg_convexE :
      g w ≤
        (θ : EReal) * g xStar + ((1 - θ : ℝ) : EReal) * g (x (n + 1)) := by
    -- Jensen's inequality for the nonsmooth term is read on the combination point.
    simpa [w, θ, add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc] using
      ((@is_convex_function_iff_segment_ineq E _ _ g hproblem.g_proper).mp hproblem.g_convex)
        xStar hxStar_eff (x (n + 1)) hxsucc_eff hθ_mem
  have hg_convex :
      (g w).toReal ≤ θ * (g xStar).toReal + (1 - θ) * (g (x (n + 1))).toReal := by
    have hgw_val :
        g w = (((g w).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (mem_effective_domain.mp hw_eff).ne
        (hproblem.g_proper.ne_bot _)).symm
    have hgxStar_val :
        g xStar = (((g xStar).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (mem_effective_domain.mp hxStar_eff).ne
        (hproblem.g_proper.ne_bot _)).symm
    have hgxsucc_val :
        g (x (n + 1)) = (((g (x (n + 1))).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (mem_effective_domain.mp hxsucc_eff).ne
        (hproblem.g_proper.ne_bot _)).symm
    have hg_convex' :
        (((g w).toReal : ℝ) : EReal) ≤
          (((θ * (g xStar).toReal + (1 - θ) * (g (x (n + 1))).toReal : ℝ)) : EReal) := by
      rw [hgw_val, hgxStar_val, hgxsucc_val] at hg_convexE
      simpa [EReal.coe_add, EReal.coe_mul] using hg_convexE
    exact EReal.coe_le_coe_iff.mp hg_convex'
  have hf_convex :
      f w ≤ θ * f xStar + (1 - θ) * f (x (n + 1)) := by
    -- The smooth term is convex on `Set.univ`, so it satisfies the same Jensen bound.
    simpa only [w, smul_eq_mul] using
      hproblem.f_convex.2 (x := xStar) (y := x (n + 1))
        (by simp) (by simp) hθ_nonneg hone_sub_nonneg (by nlinarith)
  have hw_toReal :
      ((f.toEReal + g) w).toReal = f w + (g w).toReal := by
    rw [hw_obj, EReal.toReal_coe]
  have hupper_real :
      ((f.toEReal + g) w).toReal ≤
        (1 - θ) *
            (((f.toEReal + g) (x (n + 1))).toReal - FOpt) +
          FOpt := by
    -- Add the convex bounds for `f` and `g`, then substitute `F(x*) = FOpt`.
    rw [hw_toReal, hxsucc_toReal]
    nlinarith [hf_convex, hg_convex, hxStar_toReal]
  exact hupper_real

/-- The initial energy is bounded by the squared initial distance to an
optimizer on the exact source surface `2 / L_0`. -/
lemma mfistaInitialEnergyBound
    (htraj : hproblem.IsMfistaTrajectory x y z L)
    (hrule : hproblem.SublinearRateStepsizeRule y L α)
    (hxStar : xStar ∈ XStar) :
    let vR : ℕ → ℝ :=
      fun n ↦ ((f.toEReal + g) (x n)).toReal - FOpt
    ‖mfistaResidualToOptimal x z xStar 0‖ ^ (2 : ℕ) +
        (2 / (L 0 : ℝ)) * fista_momentum_sequence 0 ^ (2 : ℕ) * vR 1 ≤
      ‖x 0 - xStar‖ ^ (2 : ℕ) := by
  have hfinite {p : E} (hp : p ∈ effective_domain g) :
      (f.toEReal + g) p = ((f p + (g p).toReal : ℝ) : EReal) := by
    simpa only [Function.toEReal_apply, EReal.toReal_coe] using
      (IsConvexCompositeSmoothMinimizationProblem.add_apply_eq_coe_toReal_add_of_mem_effective_domain_g
        (hproblem := hproblem.toIsConvexCompositeSmoothMinimizationProblem) hp)
  dsimp
  have hL0_pos : 0 < (L 0 : ℝ) := PosReal.coe_pos (L 0)
  have hxStar_eff :
      xStar ∈ effective_domain g :=
    IsConvexCompositeSmoothMinimizationProblem.mem_effective_domain_g_of_mem_optimalSet
      hproblem.toIsConvexCompositeSmoothMinimizationProblem hxStar
  have hx1_eff :
      x 1 ∈ effective_domain g :=
    mfistaPositiveIterate_memEffectiveDomainG (hproblem := hproblem) htraj 0
  have hz0_eff :
      z 0 ∈ effective_domain g := by
    simpa [@is_mfista_trajectory.z_eq E _ _ _ f g
        hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x y z L htraj 0, IsFastProximalGradientProblem.proxPoint] using
      (@prox_grad_operator_mem_effective_domain_g E _ _ _ f.toEReal g
        hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ (L 0)
        (interior_effective_domain_point_of_real f (y 0)))
  have hxStar_value :
      (f.toEReal + g) xStar = (FOpt : EReal) :=
    IsConvexCompositeSmoothMinimizationProblem.objective_eq_optimalValue_of_mem_optimalSet
      (h := hproblem.toIsConvexCompositeSmoothMinimizationProblem)
      hxStar
  have hxStar_toReal :
      ((f.toEReal + g) xStar).toReal = FOpt := by
    rw [hxStar_value, EReal.toReal_coe]
  have hxStar_sum_toReal :
      f xStar + (g xStar).toReal = FOpt := by
    rw [← hxStar_toReal]
    rw [hfinite hxStar_eff, EReal.toReal_coe]
  have haccepted0 :
      ((L 0 : ℝ) / 2) * ‖xStar - z 0‖ ^ (2 : ℕ) -
          ((L 0 : ℝ) / 2) * ‖xStar - x 0‖ ^ (2 : ℕ) ≤
        FOpt - ((f.toEReal + g) (z 0)).toReal := by
    have hgap0 :=
      mfistaAcceptedProxGapReal
        (hproblem := hproblem) (xPoint := xStar) (yPoint := y 0) (Lbar := L 0)
        hxStar_eff
        (hproblem.sublinearRateStepsizeRule_accepts hrule 0)
    rw [hfinite hxStar_eff, EReal.toReal_coe] at hgap0
    rw [hxStar_sum_toReal] at hgap0
    -- Normalize the optimizer value, the initial base point, and the prox-point `z 0`.
    simpa [interior_effective_domain_point_of_real,
      @is_mfista_trajectory.y_zero E _ _ _ f g
        hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x y z L htraj, @is_mfista_trajectory.z_eq E _ _ _ f g
        hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x y z L htraj 0,
      IsFastProximalGradientProblem.proxPoint, norm_sub_rev] using hgap0
  have hx1_le_z0 :
      ((f.toEReal + g) (x 1)).toReal ≤
        ((f.toEReal + g) (z 0)).toReal := by
    have hx1_le_z0E :
        (f.toEReal + g) (x 1) ≤
          (f.toEReal + g) (z 0) :=
      @is_mfista_trajectory_x_next_objective_le_prox E _ _ _ f g
        hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x y z L htraj 0
    have hx1_toReal :
        ((f.toEReal + g) (x 1)).toReal =
          f (x 1) + (g (x 1)).toReal := by
      rw [hfinite hx1_eff, EReal.toReal_coe]
    have hz0_toReal :
        ((f.toEReal + g) (z 0)).toReal =
          f (z 0) + (g (z 0)).toReal := by
      rw [hfinite hz0_eff, EReal.toReal_coe]
    rw [hfinite hx1_eff,
      hfinite hz0_eff] at hx1_le_z0E
    rw [hx1_toReal, hz0_toReal]
    exact EReal.coe_le_coe_iff.mp hx1_le_z0E
  have hx1_gap_le_z0_gap :
      ((f.toEReal + g) (x 1)).toReal - FOpt ≤
        ((f.toEReal + g) (z 0)).toReal - FOpt := by
    linarith
  have haccepted0_scaled :
      ‖z 0 - xStar‖ ^ (2 : ℕ) -
          ‖x 0 - xStar‖ ^ (2 : ℕ) ≤
        (2 / (L 0 : ℝ)) *
          (FOpt - ((f.toEReal + g) (z 0)).toReal) := by
    have hmult :
        (2 / (L 0 : ℝ)) *
            (((L 0 : ℝ) / 2) * ‖xStar - z 0‖ ^ (2 : ℕ) -
              ((L 0 : ℝ) / 2) * ‖xStar - x 0‖ ^ (2 : ℕ)) ≤
          (2 / (L 0 : ℝ)) *
            (FOpt - ((f.toEReal + g) (z 0)).toReal) := by
      exact mul_le_mul_of_nonneg_left haccepted0 (by positivity)
    -- Clear the positive factor `L₀ / 2` from the accepted prox-gap inequality.
    have hmult' := hmult
    field_simp [hL0_pos.ne'] at hmult'
    have hmult'' :
        (‖z 0 - xStar‖ ^ (2 : ℕ) - ‖x 0 - xStar‖ ^ (2 : ℕ)) * (L 0 : ℝ) ≤
          2 * (FOpt - ((f.toEReal + g) (z 0)).toReal) := by
      simpa [norm_sub_rev, mul_comm, mul_left_comm, mul_assoc] using hmult'
    have haccepted0_scaled' :
        ‖z 0 - xStar‖ ^ (2 : ℕ) - ‖x 0 - xStar‖ ^ (2 : ℕ) ≤
          (2 * (FOpt - ((f.toEReal + g) (z 0)).toReal)) / (L 0 : ℝ) := by
      exact (le_div_iff₀ hL0_pos).2 <| by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hmult''
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using haccepted0_scaled'
  have hbase_z0 :
      ‖z 0 - xStar‖ ^ (2 : ℕ) +
          (2 / (L 0 : ℝ)) *
            (((f.toEReal + g) (z 0)).toReal - FOpt) ≤
        ‖x 0 - xStar‖ ^ (2 : ℕ) := by
    -- Rearranging the scaled accepted prox-gap gives the exact initial seed at `z 0`.
    nlinarith [haccepted0_scaled]
  have hbase_x1 :
      ‖z 0 - xStar‖ ^ (2 : ℕ) +
          (2 / (L 0 : ℝ)) *
            (((f.toEReal + g) (x 1)).toReal - FOpt) ≤
        ‖x 0 - xStar‖ ^ (2 : ℕ) := by
    have hscale :
        (2 / (L 0 : ℝ)) *
            (((f.toEReal + g) (x 1)).toReal - FOpt) ≤
          (2 / (L 0 : ℝ)) *
            (((f.toEReal + g) (z 0)).toReal - FOpt) := by
      exact mul_le_mul_of_nonneg_left hx1_gap_le_z0_gap (by positivity)
    linarith
  -- Collapse the residual `u_0 = z^0 - x*` and the seed momentum value `t_0 = 1`.
  simpa [mfistaResidualToOptimal, fista_momentum_sequence_zero, norm_sub_rev] using hbase_x1

/-- At step `n + 1`, the real objective at the MFISTA comparison point minus the trial
objective is bounded by the weighted current gap minus the next accepted gap. -/
lemma mfistaCurrentStepGapUpperBound
    (htraj : hproblem.IsMfistaTrajectory x y z L)
    (hxStar : xStar ∈ XStar)
    (n : ℕ) :
    let vR : ℕ → ℝ :=
      fun m ↦ ((f.toEReal + g) (x m)).toReal - FOpt
    let θ : ℝ := 1 / fista_momentum_sequence (n + 1)
    let w : E := θ • xStar + (1 - θ) • x (n + 1)
    ((f.toEReal + g) w).toReal -
        ((f.toEReal + g) (z (n + 1))).toReal ≤
      (1 - θ) * vR (n + 1) - vR (n + 2) := by
  have hfinite {p : E} (hp : p ∈ effective_domain g) :
      (f.toEReal + g) p = ((f p + (g p).toReal : ℝ) : EReal) := by
    simpa only [Function.toEReal_apply, EReal.toReal_coe] using
      (IsConvexCompositeSmoothMinimizationProblem.add_apply_eq_coe_toReal_add_of_mem_effective_domain_g
        (hproblem := hproblem.toIsConvexCompositeSmoothMinimizationProblem) hp)
  dsimp
  let vR : ℕ → ℝ :=
    fun m ↦ ((f.toEReal + g) (x m)).toReal - FOpt
  let θ : ℝ := 1 / fista_momentum_sequence (n + 1)
  let w : E := θ • xStar + (1 - θ) • x (n + 1)
  have hw_upper :
      ((f.toEReal + g) w).toReal ≤
        (1 - θ) * vR (n + 1) + FOpt := by
    -- First bound the comparison-point objective by convexity at the combination point.
    simpa [vR, θ, w] using
      (mfistaCombinationObjectiveUpperBoundReal
        (hproblem := hproblem) (htraj := htraj) (hxStar := hxStar) n)
  have hxnext_eff :
      x (n + 2) ∈ effective_domain g :=
    mfistaPositiveIterate_memEffectiveDomainG (hproblem := hproblem) htraj (n + 1)
  have hzsucc_eff :
      z (n + 1) ∈ effective_domain g := by
    -- The prox-gradient point at the accepted step is also finite for `g`.
    simpa [@is_mfista_trajectory.z_eq E _ _ _ f g
        hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x y z L htraj (n + 1), IsFastProximalGradientProblem.proxPoint] using
      (@prox_grad_operator_mem_effective_domain_g E _ _ _ f.toEReal g
        hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ (L (n + 1))
        (interior_effective_domain_point_of_real f (y (n + 1))))
  have hchooseE :
      (f.toEReal + g) (x (n + 2)) ≤
        (f.toEReal + g) (z (n + 1)) :=
    @is_mfista_trajectory_x_next_objective_le_prox E _ _ _ f g
        hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x y z L htraj (n + 1)
  have hchoose_real :
      ((f.toEReal + g) (x (n + 2))).toReal ≤
        ((f.toEReal + g) (z (n + 1))).toReal := by
    -- Convert the accepted-step objective comparison to the finite real layer.
    have hchoose_real' :
        f (x (n + 2)) + (g (x (n + 2))).toReal ≤
          f (z (n + 1)) + (g (z (n + 1))).toReal := by
      rw [hfinite hxnext_eff,
        hfinite hzsucc_eff] at hchooseE
      exact EReal.coe_le_coe_iff.mp hchooseE
    simpa [hfinite hxnext_eff,
      hfinite hzsucc_eff,
      EReal.toReal_coe] using! hchoose_real'
  have hsubtract :
      ((f.toEReal + g) w).toReal -
          ((f.toEReal + g) (z (n + 1))).toReal ≤
        ((f.toEReal + g) w).toReal -
          ((f.toEReal + g) (x (n + 2))).toReal := by
    -- Then replace `F(z^(n+1))` by the smaller chosen objective `F(x^(n+2))`.
    linarith
  have hgoal :
      ((f.toEReal + g) w).toReal -
          ((f.toEReal + g) (x (n + 2))).toReal ≤
        (1 - θ) * vR (n + 1) - vR (n + 2) := by
    -- Finally rewrite the terminal objective through the shifted real gap `vR (n + 2)`.
    dsimp [vR] at hw_upper ⊢
    linarith
  exact le_trans hsubtract hgoal

/-- Under the accepted curvature rule, the next MFISTA energy is bounded by the previous
energy when both objective-gap terms use the next curvature `L (n + 1)`. -/
lemma mfistaAcceptedStepEnergyBalance
    (htraj : hproblem.IsMfistaTrajectory x y z L)
    (hrule : hproblem.SublinearRateStepsizeRule y L α)
    (hxStar : xStar ∈ XStar)
    (n : ℕ) :
    let vR : ℕ → ℝ :=
      fun m ↦ ((f.toEReal + g) (x m)).toReal - FOpt
    ‖mfistaResidualToOptimal x z xStar (n + 1)‖ ^ (2 : ℕ) +
        (2 / (L (n + 1) : ℝ)) *
          fista_momentum_sequence (n + 1) ^ (2 : ℕ) * vR (n + 2) ≤
      ‖mfistaResidualToOptimal x z xStar n‖ ^ (2 : ℕ) +
        (2 / (L (n + 1) : ℝ)) *
          fista_momentum_sequence n ^ (2 : ℕ) * vR (n + 1) := by
  dsimp
  let vR : ℕ → ℝ :=
    fun m ↦ ((f.toEReal + g) (x m)).toReal - FOpt
  let t : ℝ := fista_momentum_sequence (n + 1)
  let θ : ℝ := 1 / t
  let w : E := θ • xStar + (1 - θ) • x (n + 1)
  have hL_pos : 0 < (L (n + 1) : ℝ) := PosReal.coe_pos (L (n + 1))
  have ht_one_le : (1 : ℝ) ≤ t := by
    simpa [t] using mfistaMomentum_one_le (n + 1)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_one_le
  have hw_eff :
      w ∈ effective_domain g := by
    -- The accepted prox-gap is applied at the same MFISTA comparison point.
    simpa [t, θ, w] using
      (mfistaCombinationPoint_memEffectiveDomain
        (hproblem := hproblem) (htraj := htraj) (hxStar := hxStar) n)
  have hprox :
      ((L (n + 1) : ℝ) / 2) * ‖w - z (n + 1)‖ ^ (2 : ℕ) -
          ((L (n + 1) : ℝ) / 2) * ‖w - y (n + 1)‖ ^ (2 : ℕ) ≤
        ((f.toEReal + g) w).toReal -
          ((f.toEReal + g) (z (n + 1))).toReal := by
    -- Read the accepted prox-gap on the real layer at step `n + 1`.
    simpa [w, θ, interior_effective_domain_point_of_real,
      @is_mfista_trajectory.z_eq E _ _ _ f g
        hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x y z L htraj (n + 1),
      IsFastProximalGradientProblem.proxPoint] using
      (mfistaAcceptedProxGapReal
        (hproblem := hproblem)
        (xPoint := w) (yPoint := y (n + 1)) (Lbar := L (n + 1))
        hw_eff
        (hproblem.sublinearRateStepsizeRule_accepts hrule (n + 1)))
  have hobj :
      ((f.toEReal + g) w).toReal -
          ((f.toEReal + g) (z (n + 1))).toReal ≤
        (1 - θ) * vR (n + 1) - vR (n + 2) := by
    -- The current-step objective side is already packaged in the normal form.
    simpa [vR, t, θ, w] using
      (mfistaCurrentStepGapUpperBound
        (hproblem := hproblem) (htraj := htraj) (hxStar := hxStar) n)
  have hraw :
      ((L (n + 1) : ℝ) / 2) * ‖w - z (n + 1)‖ ^ (2 : ℕ) -
          ((L (n + 1) : ℝ) / 2) * ‖w - y (n + 1)‖ ^ (2 : ℕ) ≤
        (1 - θ) * vR (n + 1) - vR (n + 2) := by
    -- Compose the accepted prox-gap with the current-step objective estimate.
    exact le_trans hprox hobj
  have hscaled :
      t ^ (2 : ℕ) *
          (((L (n + 1) : ℝ) / 2) * ‖w - z (n + 1)‖ ^ (2 : ℕ) -
            ((L (n + 1) : ℝ) / 2) * ‖w - y (n + 1)‖ ^ (2 : ℕ)) ≤
        t ^ (2 : ℕ) * ((1 - θ) * vR (n + 1) - vR (n + 2)) := by
    -- Scale the whole inequality by `t_(n+1)^2`, matching the Lyapunov normalization.
    exact mul_le_mul_of_nonneg_left hraw (by positivity)
  have hw_scaled :
      t • w = xStar + (t - 1) • x (n + 1) := by
    -- Rewrite the scaled comparison point into its affine form.
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have ht_div : t * (1 / t) = 1 := by
      field_simp [ht_ne]
    have ht_one_sub : t * (1 - 1 / t) = t - 1 := by
      field_simp [ht_ne]
    calc
      t • w = t • (θ • xStar + (1 - θ) • x (n + 1)) := by rfl
      _ = (t * θ) • xStar + (t * (1 - θ)) • x (n + 1) := by
        simp [smul_add, smul_smul]
      _ = xStar + (t - 1) • x (n + 1) := by
        dsimp [θ]
        rw [ht_div, ht_one_sub, one_smul]
  have hpost_vector :
      t • (w - z (n + 1)) = - mfistaResidualToOptimal x z xStar (n + 1) := by
    -- The post-step vector is exactly the residual at index `n + 1`, up to sign.
    calc
      t • (w - z (n + 1)) = t • w - t • z (n + 1) := by simp [smul_sub]
      _ = (xStar + (t - 1) • x (n + 1)) - t • z (n + 1) := by rw [hw_scaled]
      _ = -(t • z (n + 1) - (xStar + (t - 1) • x (n + 1))) := by abel
      _ = - mfistaResidualToOptimal x z xStar (n + 1) := by
        simp [mfistaResidualToOptimal, t]
  have hpre_vector :
      t • (w - y (n + 1)) = - mfistaResidualToOptimal x z xStar n := by
    -- The pre-step vector collapses to the previous residual via the MFISTA extrapolation rule.
    calc
      t • (w - y (n + 1)) = t • w - t • y (n + 1) := by simp [smul_sub]
      _ = (xStar + (t - 1) • x (n + 1)) - t • y (n + 1) := by rw [hw_scaled]
      _ = -(t • y (n + 1) - (xStar + (t - 1) • x (n + 1))) := by abel
      _ = - mfistaResidualToOptimal x z xStar n := by
        simpa [t] using
          congrArg (fun v : E ↦ -v)
            (mfistaPrestepVector_eq_previousResidual
              (hproblem := hproblem) (htraj := htraj) (xStar := xStar) n)
  have hpost :
      t ^ (2 : ℕ) * ‖w - z (n + 1)‖ ^ (2 : ℕ) =
        ‖mfistaResidualToOptimal x z xStar (n + 1)‖ ^ (2 : ℕ) := by
    -- Rewrite the post-step norm into the residual norm at index `n + 1`.
    calc
      t ^ (2 : ℕ) * ‖w - z (n + 1)‖ ^ (2 : ℕ) =
          ‖t • (w - z (n + 1))‖ ^ (2 : ℕ) := by
        rw [norm_smul]
        have ht_norm : ‖t‖ = t := Real.norm_of_nonneg (le_of_lt ht_pos)
        rw [ht_norm]
        ring
      _ = ‖mfistaResidualToOptimal x z xStar (n + 1)‖ ^ (2 : ℕ) := by
        rw [hpost_vector]
        simp
  have hpre :
      t ^ (2 : ℕ) * ‖w - y (n + 1)‖ ^ (2 : ℕ) =
        ‖mfistaResidualToOptimal x z xStar n‖ ^ (2 : ℕ) := by
    -- Rewrite the pre-step norm into the previous residual norm.
    calc
      t ^ (2 : ℕ) * ‖w - y (n + 1)‖ ^ (2 : ℕ) =
          ‖t • (w - y (n + 1))‖ ^ (2 : ℕ) := by
        rw [norm_smul]
        have ht_norm : ‖t‖ = t := Real.norm_of_nonneg (le_of_lt ht_pos)
        rw [ht_norm]
        ring
      _ = ‖mfistaResidualToOptimal x z xStar n‖ ^ (2 : ℕ) := by
        rw [hpre_vector]
        simp
  have hcoef_gap :
      t ^ (2 : ℕ) * (1 - θ) = fista_momentum_sequence n ^ (2 : ℕ) := by
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    -- Normalize the scalar coefficient `t_(n+1)^2 (1 - 1 / t_(n+1))`.
    calc
      t ^ (2 : ℕ) * (1 - θ) = t ^ (2 : ℕ) - t := by
        dsimp [θ]
        field_simp [pow_two, ht_ne]
      _ = fista_momentum_sequence n ^ (2 : ℕ) := by
        simpa [t] using mfistaMomentum_sq_sub_eq_prev_sq n
  have hscaled' :
      ((L (n + 1) : ℝ) / 2) *
          (t ^ (2 : ℕ) * ‖w - z (n + 1)‖ ^ (2 : ℕ)) -
          ((L (n + 1) : ℝ) / 2) *
            (t ^ (2 : ℕ) * ‖w - y (n + 1)‖ ^ (2 : ℕ)) ≤
        (t ^ (2 : ℕ) * (1 - θ)) * vR (n + 1) -
          t ^ (2 : ℕ) * vR (n + 2) := by
    -- Expand the scaled inequality so the norm and scalar transports can be rewritten separately.
    simpa [sub_eq_add_neg, mul_add, add_mul, mul_sub, sub_mul,
      mul_assoc, mul_left_comm, mul_comm] using hscaled
  have hrewritten :
      ((L (n + 1) : ℝ) / 2) *
          ‖mfistaResidualToOptimal x z xStar (n + 1)‖ ^ (2 : ℕ) -
          ((L (n + 1) : ℝ) / 2) *
            ‖mfistaResidualToOptimal x z xStar n‖ ^ (2 : ℕ) ≤
        fista_momentum_sequence n ^ (2 : ℕ) * vR (n + 1) -
          fista_momentum_sequence (n + 1) ^ (2 : ℕ) * vR (n + 2) := by
    -- Put the scaled balance into residual and momentum coordinates.
    have hrewritten' := hscaled'
    rw [hpost, hpre, hcoef_gap] at hrewritten'
    simpa [t] using hrewritten'
  -- Divide the balance by `L_(n+1) / 2` to recover the shared-denominator energy step.
  have hmult :
      (2 / (L (n + 1) : ℝ)) *
          ((((L (n + 1) : ℝ) / 2) *
              ‖mfistaResidualToOptimal x z xStar (n + 1)‖ ^ (2 : ℕ) -
            ((L (n + 1) : ℝ) / 2) *
              ‖mfistaResidualToOptimal x z xStar n‖ ^ (2 : ℕ))) ≤
        (2 / (L (n + 1) : ℝ)) *
          (fista_momentum_sequence n ^ (2 : ℕ) * vR (n + 1) -
            fista_momentum_sequence (n + 1) ^ (2 : ℕ) * vR (n + 2)) := by
    exact mul_le_mul_of_nonneg_left hrewritten (by positivity)
  -- Clear the positive factor `L_(n+1) / 2` after scaling the balance.
  have htwice :
      (L (n + 1) : ℝ) * ‖mfistaResidualToOptimal x z xStar (n + 1)‖ ^ (2 : ℕ) -
          (L (n + 1) : ℝ) * ‖mfistaResidualToOptimal x z xStar n‖ ^ (2 : ℕ) ≤
        2 *
          (fista_momentum_sequence n ^ (2 : ℕ) * vR (n + 1) -
            fista_momentum_sequence (n + 1) ^ (2 : ℕ) * vR (n + 2)) := by
    nlinarith [hrewritten]
  have hstep_diff :
      ‖mfistaResidualToOptimal x z xStar (n + 1)‖ ^ (2 : ℕ) -
          ‖mfistaResidualToOptimal x z xStar n‖ ^ (2 : ℕ) ≤
        (2 *
            (fista_momentum_sequence n ^ (2 : ℕ) * vR (n + 1) -
              fista_momentum_sequence (n + 1) ^ (2 : ℕ) * vR (n + 2))) /
          (L (n + 1) : ℝ) := by
    have htwice' :
        (‖mfistaResidualToOptimal x z xStar (n + 1)‖ ^ (2 : ℕ) -
            ‖mfistaResidualToOptimal x z xStar n‖ ^ (2 : ℕ)) *
            (L (n + 1) : ℝ) ≤
          2 *
            (fista_momentum_sequence n ^ (2 : ℕ) * vR (n + 1) -
              fista_momentum_sequence (n + 1) ^ (2 : ℕ) * vR (n + 2)) := by
      simpa [mul_sub, mul_comm, mul_left_comm, mul_assoc] using htwice
    exact (le_div_iff₀ hL_pos).2 <| by
      exact htwice'
  have hstep_diff' :
      ‖mfistaResidualToOptimal x z xStar (n + 1)‖ ^ (2 : ℕ) -
          ‖mfistaResidualToOptimal x z xStar n‖ ^ (2 : ℕ) ≤
        (2 / (L (n + 1) : ℝ)) *
            fista_momentum_sequence n ^ (2 : ℕ) * vR (n + 1) -
          (2 / (L (n + 1) : ℝ)) *
            fista_momentum_sequence (n + 1) ^ (2 : ℕ) * vR (n + 2) := by
    have hrewrite :
        (2 *
            (fista_momentum_sequence n ^ (2 : ℕ) * vR (n + 1) -
              fista_momentum_sequence (n + 1) ^ (2 : ℕ) * vR (n + 2))) /
            (L (n + 1) : ℝ) =
          (2 / (L (n + 1) : ℝ)) *
              fista_momentum_sequence n ^ (2 : ℕ) * vR (n + 1) -
            (2 / (L (n + 1) : ℝ)) *
              fista_momentum_sequence (n + 1) ^ (2 : ℕ) * vR (n + 2) := by
      field_simp [ne_of_gt hL_pos]
    rw [hrewrite] at hstep_diff
    exact hstep_diff
  have hshift1 :=
      add_le_add_right
        hstep_diff'
        (‖mfistaResidualToOptimal x z xStar n‖ ^ (2 : ℕ))
  have hshift1' :
      ‖mfistaResidualToOptimal x z xStar (n + 1)‖ ^ (2 : ℕ) ≤
        ‖mfistaResidualToOptimal x z xStar n‖ ^ (2 : ℕ) +
          ((2 / (L (n + 1) : ℝ)) *
              fista_momentum_sequence n ^ (2 : ℕ) * vR (n + 1) -
            (2 / (L (n + 1) : ℝ)) *
              fista_momentum_sequence (n + 1) ^ (2 : ℕ) * vR (n + 2)) := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hshift1
  have hshift2 :=
      add_le_add_right
        hshift1'
        ((2 / (L (n + 1) : ℝ)) *
          fista_momentum_sequence (n + 1) ^ (2 : ℕ) * vR (n + 2))
  simpa [vR, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hshift2

/-- The MFISTA Lyapunov energy, consisting of the squared residual norm and the real gap
scaled by `2 tₙ² / Lₙ`, is nonincreasing along a trajectory with the accepted curvature rule. -/
lemma mfistaEnergyStep
    (htraj : hproblem.IsMfistaTrajectory x y z L)
    (hrule : hproblem.SublinearRateStepsizeRule y L α)
    (hxStar : xStar ∈ XStar)
    (n : ℕ) :
    let vR : ℕ → ℝ :=
      fun m ↦ ((f.toEReal + g) (x m)).toReal - FOpt
    let ER : ℕ → ℝ :=
      fun m ↦
        ‖mfistaResidualToOptimal x z xStar m‖ ^ (2 : ℕ) +
          (2 / (L m : ℝ)) * fista_momentum_sequence m ^ (2 : ℕ) * vR (m + 1)
    ER (n + 1) ≤ ER n := by
  dsimp
  let vR : ℕ → ℝ :=
    fun m ↦ ((f.toEReal + g) (x m)).toReal - FOpt
  let ER : ℕ → ℝ :=
    fun m ↦
      ‖mfistaResidualToOptimal x z xStar m‖ ^ (2 : ℕ) +
        (2 / (L m : ℝ)) * fista_momentum_sequence m ^ (2 : ℕ) * vR (m + 1)
  have hbalance :
      ‖mfistaResidualToOptimal x z xStar (n + 1)‖ ^ (2 : ℕ) +
          (2 / (L (n + 1) : ℝ)) *
            fista_momentum_sequence (n + 1) ^ (2 : ℕ) * vR (n + 2) ≤
        ‖mfistaResidualToOptimal x z xStar n‖ ^ (2 : ℕ) +
          (2 / (L (n + 1) : ℝ)) *
            fista_momentum_sequence n ^ (2 : ℕ) * vR (n + 1) := by
    -- Start from the raw shared-denominator Lyapunov balance.
    simpa [vR] using
      (mfistaAcceptedStepEnergyBalance
        (hproblem := hproblem) (htraj := htraj) (hrule := hrule) (hxStar := hxStar) n)
  have hstepsize_mono :
      (L n : ℝ) ≤ (L (n + 1) : ℝ) :=
    (mfistaStepsizeControl (hproblem := hproblem) hrule).1 n
  have hgap_nonneg :
      0 ≤ vR (n + 1) := by
    -- The transport from `L_(n+1)` back to `L_n` is valid because the previous gap is nonnegative.
    simpa [vR] using
      (mfistaPositiveIterateGapNonneg
        (hproblem := hproblem) (htraj := htraj) n)
  have htransport :
      (2 / (L (n + 1) : ℝ)) * fista_momentum_sequence n ^ (2 : ℕ) * vR (n + 1) ≤
        (2 / (L n : ℝ)) * fista_momentum_sequence n ^ (2 : ℕ) * vR (n + 1) := by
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
        0 ≤ fista_momentum_sequence n ^ (2 : ℕ) * vR (n + 1) := by
      exact mul_nonneg (by positivity) hgap_nonneg
    -- Only the right-hand denominator changes when we transport the energy from `L_(n+1)` to `L_n`.
    have htransport' := mul_le_mul_of_nonneg_right hrecip hterm_nonneg
    simpa [mul_assoc, mul_left_comm, mul_comm] using htransport'
  have hfinal :
      ER (n + 1) ≤
        ‖mfistaResidualToOptimal x z xStar n‖ ^ (2 : ℕ) +
          (2 / (L n : ℝ)) * fista_momentum_sequence n ^ (2 : ℕ) * vR (n + 1) := by
    -- Compose the raw balance with the one-line denominator transport.
    nlinarith [hbalance, htransport]
  simpa [ER] using! hfinal

/-- An MFISTA trajectory whose curvature estimates are
chosen either by the constant rule `L_k = L_f` with `α = 1` or by backtracking procedure B3 with
`α = max {η, s / L_f}` satisfies the accelerated objective-gap bound
`F(x^k) - F_opt ≤ 2 α L_f ‖x^0 - x*‖^2 / (k + 1)^2` for every optimizer `x* ∈ X^*` and every
`k ≥ 1`. -/
theorem mfista_objective_gap_le_two_alpha_Lf_dist_sq_div_sq
    (htraj : hproblem.IsMfistaTrajectory x y z L)
    (hrule : hproblem.SublinearRateStepsizeRule y L α)
    (hxStar : xStar ∈ XStar) (k : ℕ) (hk : 1 ≤ k) :
    (f.toEReal + g) (x k) - (FOpt : EReal) ≤
      (((2 * α * (Lf : ℝ) * ‖x 0 - xStar‖ ^ (2 : ℕ)) / (k + 1 : ℝ) ^ (2 : ℕ) : ℝ) : EReal) :=
  by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hk
  let vR : ℕ → ℝ :=
    fun n ↦ ((f.toEReal + g) (x n)).toReal - FOpt
  let ER : ℕ → ℝ :=
    fun n ↦
      ‖mfistaResidualToOptimal x z xStar n‖ ^ (2 : ℕ) +
        (2 / (L n : ℝ)) * fista_momentum_sequence n ^ (2 : ℕ) * vR (n + 1)
  have henergy_le_zero : ∀ n, ER n ≤ ER 0 := by
    intro n
    induction n with
    | zero =>
        exact le_rfl
    | succ n ihn =>
        -- Iterate the one-step Lyapunov contraction from `ER n` down to the initial energy.
        exact le_trans
          (by
            simpa [ER, vR] using
              (mfistaEnergyStep
                (hproblem := hproblem) (htraj := htraj) (hrule := hrule)
                (hxStar := hxStar) n))
          ihn
  have hinitial :
      ER 0 ≤ ‖x 0 - xStar‖ ^ (2 : ℕ) := by
    -- The initial energy is already bounded by the starting distance to the optimizer.
    simpa [ER, vR] using
      (mfistaInitialEnergyBound
        (hproblem := hproblem) (htraj := htraj) (hrule := hrule) (hxStar := hxStar))
  have henergyK :
      ER K ≤ ‖x 0 - xStar‖ ^ (2 : ℕ) := by
    exact le_trans (henergy_le_zero K) hinitial
  have hgap_term :
      (2 / (L K : ℝ)) * fista_momentum_sequence K ^ (2 : ℕ) * vR (K + 1) ≤
        ‖x 0 - xStar‖ ^ (2 : ℕ) := by
    have hdrop :
        (2 / (L K : ℝ)) * fista_momentum_sequence K ^ (2 : ℕ) * vR (K + 1) ≤ ER K := by
      -- Drop the nonnegative residual norm from the Lyapunov energy.
      dsimp [ER]
      have hres_nonneg :
          0 ≤ ‖mfistaResidualToOptimal x z xStar K‖ ^ (2 : ℕ) := by positivity
      nlinarith
    exact le_trans hdrop henergyK
  have hstepsize_cap :
      (L K : ℝ) ≤ α * (Lf : ℝ) :=
    (mfistaStepsizeControl (hproblem := hproblem) hrule).2 K
  have hLf_pos : 0 < (Lf : ℝ) :=
    hproblem.sublinearRateStepsizeRule_lf_pos hrule
  have hαLf_pos : 0 < α * (Lf : ℝ) := by
    exact lt_of_lt_of_le (PosReal.coe_pos (L K)) hstepsize_cap
  have hvR_nonneg : 0 ≤ vR (K + 1) := by
    -- The final real gap is nonnegative because `x^(K+1)` lies in `effective_domain g`.
    simpa [vR] using
      (mfistaPositiveIterateGapNonneg
        (hproblem := hproblem) (htraj := htraj) K)
  have hscaled_gap :
      2 * fista_momentum_sequence K ^ (2 : ℕ) * vR (K + 1) ≤
        α * (Lf : ℝ) * ‖x 0 - xStar‖ ^ (2 : ℕ) := by
    have hmul :
        (L K : ℝ) *
            ((2 / (L K : ℝ)) * fista_momentum_sequence K ^ (2 : ℕ) * vR (K + 1)) ≤
          (L K : ℝ) * ‖x 0 - xStar‖ ^ (2 : ℕ) := by
      exact mul_le_mul_of_nonneg_left hgap_term (le_of_lt (PosReal.coe_pos (L K)))
    have hmul' :
        2 * fista_momentum_sequence K ^ (2 : ℕ) * vR (K + 1) ≤
          (L K : ℝ) * ‖x 0 - xStar‖ ^ (2 : ℕ) := by
      -- Clear the positive denominator `L_K` from the gap estimate.
      have hmul'' := hmul
      field_simp [ne_of_gt (PosReal.coe_pos (L K))] at hmul''
      nlinarith [hmul'', PosReal.coe_pos (L K)]
    exact le_trans hmul' <|
      mul_le_mul_of_nonneg_right hstepsize_cap (by positivity)
  have hmomentum_lower :
      (((K : ℝ) + 2) / 2) ≤ fista_momentum_sequence K := by
    exact
      fista_momentum_sequence_lower_bound
        (t := fista_momentum_sequence)
        (h0 := fista_momentum_sequence_zero)
        (hsucc := fista_momentum_sequence_succ)
        K
  have hmomentum_sq :
      ((K : ℝ) + 2) ^ (2 : ℕ) ≤ 4 * fista_momentum_sequence K ^ (2 : ℕ) := by
    -- Square the standard lower bound `((K : ℝ) + 2) / 2 ≤ t_K`.
    have hdouble :
        (K : ℝ) + 2 ≤ 2 * fista_momentum_sequence K := by
      nlinarith [hmomentum_lower]
    nlinarith [hdouble]
  have hscaled_final :
      ((K : ℝ) + 2) ^ (2 : ℕ) * vR (K + 1) ≤
        2 * α * (Lf : ℝ) * ‖x 0 - xStar‖ ^ (2 : ℕ) := by
    have hleft :
        ((K : ℝ) + 2) ^ (2 : ℕ) * vR (K + 1) ≤
          (4 * fista_momentum_sequence K ^ (2 : ℕ)) * vR (K + 1) := by
      exact mul_le_mul_of_nonneg_right hmomentum_sq hvR_nonneg
    have hright :
        (4 * fista_momentum_sequence K ^ (2 : ℕ)) * vR (K + 1) ≤
          2 * α * (Lf : ℝ) * ‖x 0 - xStar‖ ^ (2 : ℕ) := by
      nlinarith [hscaled_gap]
    exact le_trans hleft hright
  have hk_den_pos :
      0 < ((K : ℝ) + 2) ^ (2 : ℕ) := by
    positivity
  have hreal :
      vR (K + 1) ≤
        (2 * α * (Lf : ℝ) * ‖x 0 - xStar‖ ^ (2 : ℕ)) /
          ((K : ℝ) + 2) ^ (2 : ℕ) := by
    -- Divide the scaled bound by the positive factor `((K : ℝ) + 2)^2`.
    exact (le_div_iff₀ hk_den_pos).2 <| by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hscaled_final
  have hK_eff :
      x (K + 1) ∈ effective_domain g :=
    mfistaPositiveIterate_memEffectiveDomainG (hproblem := hproblem) htraj K
  have hK_eff' :
      x (1 + K) ∈ effective_domain g := by
    simpa [Nat.add_comm] using hK_eff
  have hreal' :
      vR (K + 1) ≤
        (2 * α * (Lf : ℝ) * ‖x 0 - xStar‖ ^ (2 : ℕ)) /
          (((K + 1 : ℕ) : ℝ) + 1) ^ (2 : ℕ) := by
    have hdenom :
        ((K : ℝ) + 2) ^ (2 : ℕ) = ((K : ℝ) + (1 + 1)) ^ (2 : ℕ) := by
      ring
    rw [Nat.cast_add, Nat.cast_one, add_assoc]
    rw [← hdenom]
    exact hreal
  -- Convert the final real estimate back to the public `EReal` objective-gap statement.
  rw [← objectiveMinusFOpt_eq_coe_sub_toReal_of_memEffectiveDomainG
    (hproblem := hproblem.toIsConvexCompositeSmoothMinimizationProblem) hK_eff']
  simpa [vR, Nat.add_comm, Nat.cast_add, Nat.cast_one, mul_assoc, mul_left_comm, mul_comm] using
    (EReal.coe_le_coe_iff.mpr hreal')

end

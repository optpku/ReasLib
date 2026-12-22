/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.MetricProjection
public import ReasLib.Optimization.Proximal.Norm
public import ReasLib.Optimization.Proximal.Optimality
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Proximal mappings for distance to a convex set

Let `C` be a nonempty complete convex subset of a real inner product space,
and let `p` be the metric projection of `x` onto `C`. For a nonnegative
weight `λ`, the proximal point of `λ * dist(·, C)` moves from `x` toward `p`
by distance `λ`, stopping at `p` if it reaches the set. For the penalty
`(λ / 2) * dist(·, C)²`, the proximal point lies a fraction `λ / (1 + λ)`
of the way from `x` to `p`. Both formulas characterize singleton proximal sets.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

@[expose] public section

universe u

noncomputable section

open Metric
open AffineMap

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (C : Set E) (hC_nonempty : C.Nonempty) (hC_complete : IsComplete C)
    (hC_convex : Convex ℝ C)

/-- The distance proximal objective is bounded below by the projection residual objective and projection displacement defect. -/
theorem infDist_prox_objective_lower_bound_by_projection_residual
    (lam : ℝ) (x y : E) :
    (lam * ‖y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y‖ : ℝ)
        + (1 / 2 : ℝ) * ‖(y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y) - (x - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x)‖ ^ 2
        + (1 / 2 : ℝ) * ‖((metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y : E) - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x)‖ ^ 2
      ≤
      (lam * infDist y C : ℝ) + (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
  let a : E := (y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y) - (x - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x)
  let b : E := (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y : E) - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x
  have hy_dist : infDist y C = ‖y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y‖ := by
    calc
      infDist y C = dist y (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y) := by
        simpa using
          infDist_eq_dist_metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y
      _ = ‖y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y‖ := by rw [dist_eq_norm]
  have hx_proj :=
    inner_sub_metricProjectionOfComplete_le_zero
      C hC_nonempty hC_complete hC_convex x (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y) (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y).2
  have hy_proj :=
    inner_sub_metricProjectionOfComplete_le_zero
      C hC_nonempty hC_complete hC_convex y (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x) (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x).2
  have hy_proj' : 0 ≤ inner ℝ (y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y) ((metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y : E) - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x) := by
    have hy_proj'' : inner ℝ (y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y) (-(((metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y : E) - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x))) ≤ 0 := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hy_proj
    rw [inner_neg_right] at hy_proj''
    linarith
  have hcross : 0 ≤ inner ℝ a b := by
    have hcross' :
        0 ≤ inner ℝ (y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y) b - inner ℝ (x - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x) b := by
      dsimp [b]
      linarith
    simpa [a, b, inner_sub_left] using hcross'
  have hyx : y - x = a + b := by
    dsimp [a, b]
    abel
  have hnorm :
      ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
    calc
      ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ ‖a‖ ^ 2 + 2 * inner ℝ a b + ‖b‖ ^ 2 := by
        nlinarith
      _ = ‖a + b‖ ^ 2 := by
        rw [norm_add_sq_real]
      _ = ‖y - x‖ ^ 2 := by rw [hyx]
  have hhalf :
      (1 / 2 : ℝ) * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
    exact mul_le_mul_of_nonneg_left hnorm (by norm_num)
  have hmain :
      (lam * ‖y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y‖ : ℝ)
          + (1 / 2 : ℝ) * ‖a‖ ^ 2
          + (1 / 2 : ℝ) * ‖b‖ ^ 2
        ≤
        (lam * ‖y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y‖ : ℝ) + (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
    have hmain' :
        (lam * ‖y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y‖ : ℝ)
            + (1 / 2 : ℝ) * (‖a‖ ^ 2 + ‖b‖ ^ 2)
          ≤
          (lam * ‖y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y‖ : ℝ) + (1 / 2 : ℝ) * ‖y - x‖ ^ 2 :=
      by
        simpa [add_comm, add_left_comm, add_assoc] using
          add_le_add_right hhalf (lam * ‖y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y‖)
    simpa [mul_add, add_assoc, add_left_comm, add_comm] using hmain'
  -- Replacing `infDist y C` by the realized projection distance gives the stated lower bound.
  simpa [a, b, hy_dist] using hmain

/-- The projection-centered shrinkage candidate equals the piecewise affine point determined by the distance to the set. -/
theorem distance_prox_candidate_eq_piecewise_target
    (lam : ℝ) (x : E) :
    (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x : E) + (1 - lam / max ‖x - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x‖ lam) • (x - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x) =
      if lam < infDist x C then
        lineMap x (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x) (lam / infDist x C)
      else
        metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x := by
  have hpdist : ‖x - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x‖ = infDist x C := by
    calc
      ‖x - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x‖ = dist x (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x) := by rw [dist_eq_norm]
      _ = infDist x C := by
        simpa using
          (infDist_eq_dist_metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x).symm
  by_cases hlt : lam < infDist x C
  · have hmax : max ‖x - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x‖ lam = ‖x - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x‖ := by
      rw [hpdist, max_eq_left (le_of_lt hlt)]
    -- On the active branch, the shrinkage point is the affine interpolation from `x` to `metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x`.
    rw [ite_eq_left hlt, hmax, hpdist, AffineMap.lineMap_apply_module]
    rw [smul_sub]
    module
  · have hdist_le : infDist x C ≤ lam := le_of_not_gt hlt
    have hmax : max ‖x - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x‖ lam = lam := by
      rw [hpdist, max_eq_right hdist_le]
    by_cases hlam_zero : lam = 0
    · have hdist_zero : infDist x C = 0 := by
        have hdist_nonneg : 0 ≤ infDist x C := infDist_nonneg
        linarith
      have hx_eq_proj : x = metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x := by
        have hnorm_zero : ‖x - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x‖ = 0 := by simpa [hpdist] using hdist_zero
        exact sub_eq_zero.mp <| norm_eq_zero.mp hnorm_zero
      have hproj_fix : metricProjectionOfComplete C hC_nonempty hC_complete hC_convex (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x) = metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x := by
        simpa using
          metricProjection_eq_along_projection_ray
            C hC_nonempty hC_complete hC_convex x 0 le_rfl
      rw [ite_eq_right hlt]
      rw [hmax, hlam_zero]
      rw [hx_eq_proj, hproj_fix, sub_self, smul_zero, add_zero]
    · have hcoeff_zero : 1 - lam / max ‖x - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x‖ lam = 0 := by
        rw [hmax, div_self hlam_zero, sub_self]
      rw [ite_eq_right hlt]
      simp [hcoeff_zero]

/-- The proximal mapping of the distance penalty to a nonempty complete convex set is the singleton given by the canonical piecewise projection formula. -/
theorem prox_infDist_eq_singleton_piecewise_metricProjection
    (lam : ℝ) (hlam : 0 ≤ lam) (x : E) :
    prox[fun y : E ↦ ((lam * infDist y C : ℝ) : EReal)] x =
      {if lam < infDist x C then
        lineMap x (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x) (lam / infDist x C)
      else
        metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x} := by
  by_cases hlam_zero : lam = 0
  · subst lam
    have hprox :
        prox[fun y : E ↦ (((0 : ℝ) * infDist y C : ℝ) : EReal)] x = {x} := by
      simpa using! (prox_zero_eq_singleton x)
    rw [hprox]
    apply congrArg Set.singleton
    have hpiece :=
      distance_prox_candidate_eq_piecewise_target
        C hC_nonempty hC_complete hC_convex 0 x
    simpa using hpiece
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam_zero)
  let p : E := metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x
  let v : E := (1 - lam / max ‖x - p‖ lam) • (x - p)
  let u : E := p + v
  have hpdist : ‖x - p‖ = infDist x C := by
    calc
      ‖x - p‖ = dist x (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x) := by
        rw [show p = (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x : E) by rfl, dist_eq_norm]
      _ = infDist x C := by
        simpa using
          (infDist_eq_dist_metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x).symm
  have hv_prox :
      prox[norm_penalty lam] (x - p) = {v} := by
    simpa [p, v] using prox_norm_penalty_eq_singleton_shrinkage lam hlam_pos (x - p)
  have hv_mem : v ∈ prox[norm_penalty lam] (x - p) := by
    rw [hv_prox]
    simp
  have hv_min :
      ∀ z : E,
        (lam * ‖v‖ : ℝ) + (1 / 2 : ℝ) * ‖v - (x - p)‖ ^ 2
          ≤
          (lam * ‖z‖ : ℝ) + (1 / 2 : ℝ) * ‖z - (x - p)‖ ^ 2 := by
    intro z
    have hv_min_ereal :
        proximal_objective (norm_penalty lam) (x - p) v ≤
          proximal_objective (norm_penalty lam) (x - p) z := by
      rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hv_mem
      exact hv_mem z
    have hv_min_real :
        (((lam * ‖v‖ : ℝ) + (1 / 2 : ℝ) * ‖v - (x - p)‖ ^ 2 : ℝ) : EReal)
          ≤
          (((lam * ‖z‖ : ℝ) + (1 / 2 : ℝ) * ‖z - (x - p)‖ ^ 2 : ℝ) : EReal) := by
      simpa [proximal_objective_apply, norm_penalty_apply]
        using hv_min_ereal
    exact_mod_cast hv_min_real
  have hcoeff_nonneg : 0 ≤ 1 - lam / max ‖x - p‖ lam := by
    have hmax_nonneg : 0 ≤ max ‖x - p‖ lam := le_trans hlam (le_max_right _ _)
    have hdiv_le_one : lam / max ‖x - p‖ lam ≤ 1 := by
      by_cases hmax_zero : max ‖x - p‖ lam = 0
      · have hlam_zero : lam = 0 := by
          have : lam ≤ 0 := by simpa [hmax_zero] using (le_max_right ‖x - p‖ lam)
          linarith
        simp [hlam_zero]
      · have hmax_pos : 0 < max ‖x - p‖ lam := by
          exact lt_of_le_of_ne hmax_nonneg (by simpa [eq_comm] using hmax_zero)
        exact (div_le_one hmax_pos).2 (le_max_right ‖x - p‖ lam)
    linarith
  have hPu : metricProjectionOfComplete C hC_nonempty hC_complete hC_convex u = metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x := by
    -- The candidate lies on the projection ray from `metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x` through `x`.
    simpa [p, u, v] using
      metricProjection_eq_along_projection_ray
        C hC_nonempty hC_complete hC_convex x
        (1 - lam / max ‖x - p‖ lam)
        hcoeff_nonneg
  have hu_obj_eq :
      (lam * infDist u C : ℝ) + (1 / 2 : ℝ) * ‖u - x‖ ^ 2
        =
        (lam * ‖v‖ : ℝ) + (1 / 2 : ℝ) * ‖v - (x - p)‖ ^ 2 := by
    have hu_dist : infDist u C = ‖u - p‖ := by
      calc
        infDist u C = dist u (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex u) := by
          simpa using
            infDist_eq_dist_metricProjectionOfComplete C hC_nonempty hC_complete hC_convex u
        _ = dist u (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x) := by rw [hPu]
        _ = ‖u - p‖ := by rw [show p = (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x : E) by rfl, dist_eq_norm]
    have hu_sub_p : u - p = v := by
      dsimp [u]
      abel
    have hu_sub_x : u - x = v - (x - p) := by
      dsimp [u]
      abel
    rw [hu_dist, hu_sub_p, hu_sub_x]
  have hu_mem :
      u ∈ prox[fun y : E ↦ ((lam * infDist y C : ℝ) : EReal)] x := by
    rw [mem_proximal_mapping_iff, isMinOn_univ_iff]
    intro y
    let r : E := y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y
    have hv_le_r :
        (lam * ‖v‖ : ℝ) + (1 / 2 : ℝ) * ‖v - (x - p)‖ ^ 2
          ≤
          (lam * ‖r‖ : ℝ) + (1 / 2 : ℝ) * ‖r - (x - p)‖ ^ 2 :=
      hv_min r
    have hr_le_obj :
        (lam * ‖r‖ : ℝ) + (1 / 2 : ℝ) * ‖r - (x - p)‖ ^ 2
          ≤
          (lam * infDist y C : ℝ) + (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
      have hdefect_nonneg : 0 ≤ (1 / 2 : ℝ) * ‖((metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y : E) - p)‖ ^ 2 := by positivity
      have hlower :
          (lam * ‖r‖ : ℝ)
              + (1 / 2 : ℝ) * ‖r - (x - p)‖ ^ 2
              + (1 / 2 : ℝ) * ‖((metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y : E) - p)‖ ^ 2
            ≤
            (lam * infDist y C : ℝ) + (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
        simpa [p, r] using
          infDist_prox_objective_lower_bound_by_projection_residual
            C hC_nonempty hC_complete hC_convex lam x y
      linarith
    have hu_le_real :
        (lam * infDist u C : ℝ) + (1 / 2 : ℝ) * ‖u - x‖ ^ 2
          ≤
          (lam * infDist y C : ℝ) + (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
      calc
        (lam * infDist u C : ℝ) + (1 / 2 : ℝ) * ‖u - x‖ ^ 2
            = (lam * ‖v‖ : ℝ) + (1 / 2 : ℝ) * ‖v - (x - p)‖ ^ 2 := hu_obj_eq
        _ ≤ (lam * ‖r‖ : ℝ) + (1 / 2 : ℝ) * ‖r - (x - p)‖ ^ 2 := hv_le_r
        _ ≤ (lam * infDist y C : ℝ) + (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := hr_le_obj
    have hu_le_ereal :
        (((lam * infDist u C : ℝ) + (1 / 2 : ℝ) * ‖u - x‖ ^ 2 : ℝ) : EReal)
          ≤
          (((lam * infDist y C : ℝ) + (1 / 2 : ℝ) * ‖y - x‖ ^ 2 : ℝ) : EReal) := by
      exact_mod_cast hu_le_real
    simpa [proximal_objective_apply] using hu_le_ereal
  have hu_min :
      ∀ y : E,
        proximal_objective (fun y : E ↦ ((lam * infDist y C : ℝ) : EReal)) x u ≤
          proximal_objective (fun y : E ↦ ((lam * infDist y C : ℝ) : EReal)) x y := by
    rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hu_mem
    exact hu_mem
  have hprox_singleton :
      prox[fun y : E ↦ ((lam * infDist y C : ℝ) : EReal)] x = {u} := by
    ext y
    constructor
    · intro hy
      let q : E := metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y
      let r : E := y - metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y
      have hy_min :
          ∀ z : E,
            proximal_objective (fun y : E ↦ ((lam * infDist y C : ℝ) : EReal)) x y ≤
              proximal_objective (fun y : E ↦ ((lam * infDist y C : ℝ) : EReal)) x z := by
        rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hy
        exact hy
      have hy_eq_u :
          proximal_objective (fun y : E ↦ ((lam * infDist y C : ℝ) : EReal)) x y =
            proximal_objective (fun y : E ↦ ((lam * infDist y C : ℝ) : EReal)) x u :=
        le_antisymm (hy_min u) (hu_min y)
      have hy_eq_u_real :
          (lam * infDist y C : ℝ) + (1 / 2 : ℝ) * ‖y - x‖ ^ 2
            =
            (lam * infDist u C : ℝ) + (1 / 2 : ℝ) * ‖u - x‖ ^ 2 := by
        have hy_eq_u_ereal :
            (((lam * infDist y C : ℝ) + (1 / 2 : ℝ) * ‖y - x‖ ^ 2 : ℝ) : EReal)
              =
              (((lam * infDist u C : ℝ) + (1 / 2 : ℝ) * ‖u - x‖ ^ 2 : ℝ) : EReal) := by
          simpa [proximal_objective_apply] using hy_eq_u
        exact_mod_cast hy_eq_u_ereal
      have hlower :
          (lam * ‖r‖ : ℝ)
              + (1 / 2 : ℝ) * ‖r - (x - p)‖ ^ 2
              + (1 / 2 : ℝ) * ‖q - p‖ ^ 2
            ≤
            (lam * infDist y C : ℝ) + (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
        simpa [p, q, r] using
          infDist_prox_objective_lower_bound_by_projection_residual
            C hC_nonempty hC_complete hC_convex lam x y
      have hdefect_nonneg : 0 ≤ (1 / 2 : ℝ) * ‖q - p‖ ^ 2 := by positivity
      have hupper :
          (lam * ‖r‖ : ℝ) + (1 / 2 : ℝ) * ‖r - (x - p)‖ ^ 2 + (1 / 2 : ℝ) * ‖q - p‖ ^ 2
            ≤
            (lam * ‖v‖ : ℝ) + (1 / 2 : ℝ) * ‖v - (x - p)‖ ^ 2 := by
        calc
          (lam * ‖r‖ : ℝ) + (1 / 2 : ℝ) * ‖r - (x - p)‖ ^ 2 + (1 / 2 : ℝ) * ‖q - p‖ ^ 2
              ≤
              (lam * infDist y C : ℝ) + (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := hlower
          _ = (lam * infDist u C : ℝ) + (1 / 2 : ℝ) * ‖u - x‖ ^ 2 := hy_eq_u_real
          _ = (lam * ‖v‖ : ℝ) + (1 / 2 : ℝ) * ‖v - (x - p)‖ ^ 2 := hu_obj_eq
      have hv_le_r :
          (lam * ‖v‖ : ℝ) + (1 / 2 : ℝ) * ‖v - (x - p)‖ ^ 2
            ≤
            (lam * ‖r‖ : ℝ) + (1 / 2 : ℝ) * ‖r - (x - p)‖ ^ 2 :=
        hv_min r
      have hr_eq_v_value :
          (lam * ‖r‖ : ℝ) + (1 / 2 : ℝ) * ‖r - (x - p)‖ ^ 2
            =
            (lam * ‖v‖ : ℝ) + (1 / 2 : ℝ) * ‖v - (x - p)‖ ^ 2 := by
        linarith
      have hdefect_zero : (1 / 2 : ℝ) * ‖q - p‖ ^ 2 = 0 := by
        linarith
      have hq_eq_p : q = p := by
        have hnorm_zero : ‖q - p‖ = 0 := by
          nlinarith [sq_nonneg ‖q - p‖, hdefect_zero]
        exact sub_eq_zero.mp <| norm_eq_zero.mp hnorm_zero
      have hr_mem :
          r ∈ prox[norm_penalty lam] (x - p) := by
        rw [mem_proximal_mapping_iff, isMinOn_univ_iff]
        intro z
        have hz : (lam * ‖v‖ : ℝ) + (1 / 2 : ℝ) * ‖v - (x - p)‖ ^ 2
            ≤ (lam * ‖z‖ : ℝ) + (1 / 2 : ℝ) * ‖z - (x - p)‖ ^ 2 :=
          hv_min z
        have hr_real :
            (lam * ‖r‖ : ℝ) + (1 / 2 : ℝ) * ‖r - (x - p)‖ ^ 2
              ≤
              (lam * ‖z‖ : ℝ) + (1 / 2 : ℝ) * ‖z - (x - p)‖ ^ 2 := by
          linarith [hr_eq_v_value, hz]
        have hr_ereal :
            (((lam * ‖r‖ : ℝ) + (1 / 2 : ℝ) * ‖r - (x - p)‖ ^ 2 : ℝ) : EReal)
              ≤
              (((lam * ‖z‖ : ℝ) + (1 / 2 : ℝ) * ‖z - (x - p)‖ ^ 2 : ℝ) : EReal) := by
          exact_mod_cast hr_real
        simpa [proximal_objective_apply, norm_penalty_apply] using hr_ereal
      have hr_eq_v : r = v := by
        rw [hv_prox] at hr_mem
        simpa using hr_mem
      rw [Set.mem_singleton_iff]
      calc
        y = q + r := by
          dsimp [q, r]
          abel
        _ = p + v := by rw [hq_eq_p, hr_eq_v]
        _ = u := by rfl
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact hu_mem
  have hu_piecewise :
      u =
        if lam < infDist x C then
          lineMap x (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x) (lam / infDist x C)
        else
          metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x := by
    simpa [p, u, v] using
      distance_prox_candidate_eq_piecewise_target C hC_nonempty hC_complete hC_convex lam x
  calc
    prox[fun y : E ↦ ((lam * infDist y C : ℝ) : EReal)] x = {u} := hprox_singleton
    _ = {if lam < infDist x C then lineMap x (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x) (lam / infDist x C) else metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x} := by
      rw [hu_piecewise]

-- Local declaration justification (source-local notation): the source theorem statements use `P` as a compact projection abbreviation; keeping it local preserves readable proof terms without exporting syntax.
local notation "P" => metricProjectionOfComplete C hC_nonempty hC_complete hC_convex

/-- The weighted quadratic objective with centers `x` and `c` completes the square at
`lineMap x c (λ / (λ + 1))`. -/
lemma two_point_quadratic_eq_completed_square
    (x c y : E) (lam : ℝ) (hlam : 0 ≤ lam) :
    (lam / 2) * ‖y - c‖ ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) =
      ((lam + 1) / 2) * ‖y - lineMap x c (lam / (lam + 1))‖ ^ (2 : ℕ) +
        (lam / (2 * (lam + 1))) * ‖x - c‖ ^ (2 : ℕ) := by
  let z : E := lineMap x c (lam / (lam + 1))
  have hlam_one_pos : 0 < lam + 1 := add_pos_of_nonneg_of_pos hlam zero_lt_one
  have hyc := InnerProductSpace.half_norm_sub_sq_translate c z y
  have hyx := InnerProductSpace.half_norm_sub_sq_translate x z y
  have hyc' :
      (lam / 2) * ‖y - c‖ ^ (2 : ℕ) =
        (lam / 2) * ‖z - c‖ ^ (2 : ℕ) +
          lam * inner ℝ (z - c) (y - z) +
          (lam / 2) * ‖y - z‖ ^ (2 : ℕ) := by
    -- Multiply the translated quadratic identity by `λ`.
    have hyc0 := congrArg (fun t : ℝ ↦ lam * t) hyc
    nlinarith [hyc0]
  have hzc :
      z - c = ((1 : ℝ) / (lam + 1)) • (x - c) := by
    -- The affine center sits on the segment from `x` to `c` with residual weight `(λ + 1)⁻¹`.
    dsimp [z]
    rw [AffineMap.lineMap_apply_module']
    calc
      (lam / (lam + 1)) • (c - x) + x - c = ((lam / (lam + 1)) - 1) • (c - x) := by
        module
      _ = -((1 : ℝ) / (lam + 1)) • (c - x) := by
        have hcoeff : (lam / (lam + 1)) - 1 = -((1 : ℝ) / (lam + 1)) := by
          field_simp [hlam_one_pos.ne']
          ring_nf
        rw [hcoeff]
      _ = ((1 : ℝ) / (lam + 1)) • (x - c) := by
        module
  have hzx :
      z - x = (lam / (lam + 1)) • (c - x) := by
    -- The displacement from `x` to the affine center is the scaled direction from `x` to `c`.
    dsimp [z]
    rw [AffineMap.lineMap_apply_module']
    module
  have hcross :
      lam * inner ℝ (z - c) (y - z) + inner ℝ (z - x) (y - z) = 0 := by
    -- The mixed term vanishes because the chosen center balances the two quadratic weights.
    have hneg :
        (lam / (lam + 1)) • (c - x) = (-(lam / (lam + 1))) • (x - c) := by
      module
    rw [hzc, hzx, hneg, inner_smul_left, inner_smul_left]
    simp
    ring
  have hconst :
      (lam / 2) * ‖z - c‖ ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) =
        (lam / (2 * (lam + 1))) * ‖x - c‖ ^ (2 : ℕ) := by
    -- The two endpoint terms collapse to the expected constant residual.
    rw [hzc, hzx, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_sub_rev]
    rw [abs_of_pos (one_div_pos.mpr hlam_one_pos), abs_of_nonneg (div_nonneg hlam hlam_one_pos.le)]
    field_simp [hlam_one_pos.ne']
    ring
  -- Insert the translated expansions and collect the surviving constant and square terms.
  calc
    (lam / 2) * ‖y - c‖ ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ)
        = ((lam / 2) * ‖z - c‖ ^ (2 : ℕ) +
            lam * inner ℝ (z - c) (y - z) +
            (lam / 2) * ‖y - z‖ ^ (2 : ℕ)) +
          ((1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) +
            inner ℝ (z - x) (y - z) +
            (1 / 2 : ℝ) * ‖y - z‖ ^ (2 : ℕ)) := by
              rw [hyc', hyx]
    _ = ((lam / 2) * ‖z - c‖ ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ)) +
          ((lam / 2) * ‖y - z‖ ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖y - z‖ ^ (2 : ℕ)) := by
            linarith
    _ = ((lam / 2) * ‖z - c‖ ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ)) +
          (((lam + 1) / 2) * ‖y - z‖ ^ (2 : ℕ)) := by
            ring
    _ = ((lam + 1) / 2) * ‖y - z‖ ^ (2 : ℕ) +
          (lam / (2 * (lam + 1))) * ‖x - c‖ ^ (2 : ℕ) := by
            rw [hconst]
            ring
    _ = ((lam + 1) / 2) * ‖y - lineMap x c (lam / (lam + 1))‖ ^ (2 : ℕ) +
          (lam / (2 * (lam + 1))) * ‖x - c‖ ^ (2 : ℕ) := by
            simp [z]

/-- For a nonempty complete convex subset `C` of a real inner-product space and `λ ≥ 0`,
the proximal mapping of `y ↦ (λ / 2) * infDist y C ^ 2` at `x` is the singleton containing
the affine interpolation `lineMap x (P_C x) (λ / (λ + 1))`, where `P_C x` is the
canonical complete metric projection. -/
theorem prox_half_sq_infDist_eq_singleton_metricProjection
    (lam : ℝ) (hlam : 0 ≤ lam) (x : E) :
    prox[fun y ↦ (((lam / 2) * infDist y C ^ 2 : ℝ) : EReal)] x =
      {lineMap x (P x) (lam / (lam + 1))} := by
  by_cases hlam_zero : lam = 0
  · -- At `λ = 0`, the objective is identically zero, so the proximal set is `{x}`.
    subst hlam_zero
    calc
      prox[fun y ↦ ((((0 : ℝ) / 2) * infDist y C ^ 2 : ℝ) : EReal)] x = prox[0] x := by
        refine congrArg (fun f : E → EReal ↦ prox[f] x) ?_
        ext y
        simp
      _ = {x} := prox_zero_eq_singleton x
      _ = {lineMap x (P x) ((0 : ℝ) / ((0 : ℝ) + 1))} := by
        simp
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (by simpa [eq_comm] using hlam_zero)
    have hlam_one_pos : 0 < lam + 1 := add_pos_of_nonneg_of_pos hlam zero_lt_one
    let p : E := P x
    let yStar : E := lineMap x p (lam / (lam + 1))
    let constTerm : ℝ := (lam / (2 * (lam + 1))) * ‖x - p‖ ^ (2 : ℕ)
    have hp_mem : p ∈ C := (P x).2
    have hyStar_ray :
        yStar = p + ((lam + 1)⁻¹ : ℝ) • (x - p) := by
      -- The textbook affine candidate lies on the projection ray from `p` through `x`.
      dsimp [yStar, p]
      rw [AffineMap.lineMap_apply_module']
      calc
        (lam / (lam + 1)) • ((P x : E) - x) + x =
            ((lam / (lam + 1)) - 1) • ((P x : E) - x) + (P x : E) := by
              module
        _ = -((1 : ℝ) / (lam + 1)) • ((P x : E) - x) + (P x : E) := by
            have hcoeff : (lam / (lam + 1)) - 1 = -((1 : ℝ) / (lam + 1)) := by
              field_simp [hlam_one_pos.ne']
              ring_nf
            rw [hcoeff]
        _ = (P x : E) + ((lam + 1)⁻¹ : ℝ) • (x - (P x : E)) := by
            module
    have hyStar_proj : (P yStar : E) = p := by
      -- Lemma 6.43 keeps the metric projection fixed along that ray.
      have hyStar_proj_subtype :
          P yStar = P x := by
        rw [hyStar_ray]
        exact metricProjection_eq_along_projection_ray
          (C := C) (hC_nonempty := hC_nonempty) (hC_complete := hC_complete)
          (hC_convex := hC_convex) x ((lam + 1)⁻¹)
          (by positivity)
      simpa [p] using congrArg Subtype.val hyStar_proj_subtype
    have hproj_le (c : E) (hc : c ∈ C) : ‖x - p‖ ≤ ‖x - c‖ := by
      -- The chosen metric projection realizes the minimum distance to `C`.
      have h_bdd : BddBelow (Set.range fun w : C ↦ ‖x - w‖) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨w, rfl⟩
        exact norm_nonneg _
      have h_inf_le : (⨅ w : C, ‖x - w‖) ≤ ‖x - c‖ := by
        simpa using ciInf_le h_bdd ⟨c, hc⟩
      have hproj :
          ‖x - p‖ = ⨅ w : C, ‖x - w‖ := by
        simpa [p] using
          norm_sub_metricProjectionOfComplete_eq_iInf C hC_nonempty hC_complete hC_convex x
      exact le_trans hproj.le h_inf_le
    have hobjective_eq (y : E) :
        (lam / 2) * infDist y C ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) =
          ((lam + 1) / 2) * ‖y - lineMap x (P y) (lam / (lam + 1))‖ ^ (2 : ℕ) +
            (lam / (2 * (lam + 1))) * ‖x - P y‖ ^ (2 : ℕ) := by
      -- Rewrite the distance through the projection point and then complete the square.
      have hy_dist : infDist y C = ‖y - P y‖ := by
        calc
          infDist y C = dist y (P y) := by
            simpa using
              infDist_eq_dist_metricProjectionOfComplete C hC_nonempty hC_complete hC_convex y
          _ = ‖y - P y‖ := by rw [dist_eq_norm]
      rw [hy_dist]
      exact two_point_quadratic_eq_completed_square
        x (P y) y lam hlam
    have hyStar_obj :
        (lam / 2) * infDist yStar C ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖yStar - x‖ ^ (2 : ℕ) =
          constTerm := by
      -- At the candidate point the completed-square defect vanishes.
      calc
        (lam / 2) * infDist yStar C ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖yStar - x‖ ^ (2 : ℕ)
            = ((lam + 1) / 2) * ‖yStar - lineMap x (P yStar) (lam / (lam + 1))‖ ^ (2 : ℕ) +
                (lam / (2 * (lam + 1))) * ‖x - P yStar‖ ^ (2 : ℕ) := by
                  exact hobjective_eq yStar
        _ = ((lam + 1) / 2) * ‖yStar - lineMap x p (lam / (lam + 1))‖ ^ (2 : ℕ) +
              (lam / (2 * (lam + 1))) * ‖x - p‖ ^ (2 : ℕ) := by
                rw [hyStar_proj]
        _ = constTerm := by
          simp [constTerm, yStar]
    have hyStar_mem :
        yStar ∈ prox[fun y ↦ (((lam / 2) * infDist y C ^ 2 : ℝ) : EReal)] x := by
      rw [mem_proximal_mapping_iff, isMinOn_univ_iff]
      intro y
      have hy_square_nonneg :
          0 ≤ ((lam + 1) / 2) * ‖y - lineMap x (P y) (lam / (lam + 1))‖ ^ (2 : ℕ) := by
        positivity
      have hy_proj_le : ‖x - p‖ ≤ ‖x - P y‖ := hproj_le (P y) (P y).2
      have hy_proj_sq :
          ‖x - p‖ ^ (2 : ℕ) ≤ ‖x - P y‖ ^ (2 : ℕ) := by
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hy_proj_le
      have hy_const_le :
          constTerm ≤ (lam / (2 * (lam + 1))) * ‖x - P y‖ ^ (2 : ℕ) := by
        dsimp [constTerm]
        exact mul_le_mul_of_nonneg_left hy_proj_sq (by positivity)
      have hy_real :
          (lam / 2) * infDist yStar C ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖yStar - x‖ ^ (2 : ℕ) ≤
            (lam / 2) * infDist y C ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) := by
        calc
          (lam / 2) * infDist yStar C ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖yStar - x‖ ^ (2 : ℕ)
              = constTerm := hyStar_obj
          _ ≤ (lam / (2 * (lam + 1))) * ‖x - P y‖ ^ (2 : ℕ) := hy_const_le
          _ ≤ ((lam + 1) / 2) * ‖y - lineMap x (P y) (lam / (lam + 1))‖ ^ (2 : ℕ) +
                (lam / (2 * (lam + 1))) * ‖x - P y‖ ^ (2 : ℕ) := by
                  linarith
          _ = (lam / 2) * infDist y C ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) :=
                (hobjective_eq y).symm
      have hy_ereal :
          ((((lam / 2) * infDist yStar C ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖yStar - x‖ ^ (2 : ℕ) : ℝ)) :
              EReal) ≤
            ((((lam / 2) * infDist y C ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) : ℝ)) :
              EReal) := by
        exact_mod_cast hy_real
      simpa [proximal_objective_apply, yStar] using hy_ereal
    have hyStar_min :
        ∀ y : E,
          proximal_objective
              (fun y ↦ (((lam / 2) * infDist y C ^ 2 : ℝ) : EReal)) x yStar ≤
            proximal_objective
              (fun y ↦ (((lam / 2) * infDist y C ^ 2 : ℝ) : EReal)) x y := by
      rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hyStar_mem
      exact hyStar_mem
    refine Set.eq_singleton_iff_unique_mem.2 ?_
    constructor
    · simpa [yStar] using hyStar_mem
    · intro z hz
      have hz_min :
          ∀ y : E,
            proximal_objective
                (fun y ↦ (((lam / 2) * infDist y C ^ 2 : ℝ) : EReal)) x z ≤
              proximal_objective
                (fun y ↦ (((lam / 2) * infDist y C ^ 2 : ℝ) : EReal)) x y := by
        rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hz
        exact hz
      have hz_le_star_ereal :
          proximal_objective
              (fun y ↦ (((lam / 2) * infDist y C ^ 2 : ℝ) : EReal)) x z ≤
            proximal_objective
              (fun y ↦ (((lam / 2) * infDist y C ^ 2 : ℝ) : EReal)) x yStar :=
        hz_min yStar
      have hstar_le_z_ereal :
          proximal_objective
              (fun y ↦ (((lam / 2) * infDist y C ^ 2 : ℝ) : EReal)) x yStar ≤
            proximal_objective
              (fun y ↦ (((lam / 2) * infDist y C ^ 2 : ℝ) : EReal)) x z :=
        hyStar_min z
      have hz_le_star :
          (lam / 2) * infDist z C ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) ≤ constTerm := by
        have hz_le_star_real :
            (((lam / 2) * infDist z C ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) : ℝ) :
                EReal) ≤
              (((lam / 2) * infDist yStar C ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖yStar - x‖ ^ (2 : ℕ) :
                  ℝ) : EReal) := by
          simpa [proximal_objective_apply] using hz_le_star_ereal
        have hz_le_star_real' :
            (lam / 2) * infDist z C ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) ≤
              (lam / 2) * infDist yStar C ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖yStar - x‖ ^ (2 : ℕ) := by
          exact_mod_cast hz_le_star_real
        calc
          (lam / 2) * infDist z C ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ)
              ≤ (lam / 2) * infDist yStar C ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖yStar - x‖ ^ (2 : ℕ) :=
                hz_le_star_real'
          _ = constTerm := hyStar_obj
      have hstar_le_z :
          constTerm ≤ (lam / 2) * infDist z C ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) := by
        have hstar_le_z_real :
            (((lam / 2) * infDist yStar C ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖yStar - x‖ ^ (2 : ℕ) :
                ℝ) : EReal) ≤
              (((lam / 2) * infDist z C ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) : ℝ) :
                EReal) := by
          simpa [proximal_objective_apply] using hstar_le_z_ereal
        have hstar_le_z_real' :
            (lam / 2) * infDist yStar C ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖yStar - x‖ ^ (2 : ℕ) ≤
              (lam / 2) * infDist z C ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) := by
          exact_mod_cast hstar_le_z_real
        calc
          constTerm = (lam / 2) * infDist yStar C ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖yStar - x‖ ^ (2 : ℕ) :=
            hyStar_obj.symm
          _ ≤ (lam / 2) * infDist z C ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) :=
            hstar_le_z_real'
      have hz_obj_eq_const :
          (lam / 2) * infDist z C ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) = constTerm :=
        le_antisymm hz_le_star hstar_le_z
      have hobjective_z := hobjective_eq z
      let squareTerm : ℝ :=
        ((lam + 1) / 2) * ‖z - lineMap x (P z) (lam / (lam + 1))‖ ^ (2 : ℕ)
      let projConst : ℝ :=
        (lam / (2 * (lam + 1))) * ‖x - P z‖ ^ (2 : ℕ)
      have hz_total_eq : squareTerm + projConst = constTerm := by
        calc
          squareTerm + projConst
              = (lam / 2) * infDist z C ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) := by
                  simpa [squareTerm, projConst] using hobjective_z.symm
          _ = constTerm := hz_obj_eq_const
      have hz_square_nonneg : 0 ≤ squareTerm := by
        dsimp [squareTerm]
        positivity
      have hz_proj_le : ‖x - p‖ ≤ ‖x - P z‖ := hproj_le (P z) (P z).2
      have hz_proj_sq :
          ‖x - p‖ ^ (2 : ℕ) ≤ ‖x - P z‖ ^ (2 : ℕ) := by
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hz_proj_le
      have hz_const_ge : constTerm ≤ projConst := by
        dsimp [constTerm, projConst]
        exact mul_le_mul_of_nonneg_left hz_proj_sq (by positivity)
      have hz_const_le : projConst ≤ constTerm := by
        have : projConst ≤ squareTerm + projConst := by linarith
        exact this.trans_eq hz_total_eq
      have hz_const_eq : projConst = constTerm := le_antisymm hz_const_le hz_const_ge
      have hz_square_eq_zero : squareTerm = 0 := by
        linarith [hz_total_eq, hz_const_eq]
      have hz_line :
          z = lineMap x (P z) (lam / (lam + 1)) := by
        have hz_norm_sq_zero :
            ‖z - lineMap x (P z) (lam / (lam + 1))‖ ^ (2 : ℕ) = 0 := by
          have hcoeff_pos : 0 < (lam + 1) / 2 := by positivity
          dsimp [squareTerm] at hz_square_eq_zero
          nlinarith [hz_square_eq_zero]
        exact sub_eq_zero.mp
          (norm_eq_zero.mp (eq_zero_of_pow_eq_zero hz_norm_sq_zero))
      have hz_proj_sq_eq :
          ‖x - P z‖ ^ (2 : ℕ) = ‖x - p‖ ^ (2 : ℕ) := by
        have hcoeff_pos : 0 < lam / (2 * (lam + 1)) := by positivity
        dsimp [projConst, constTerm] at hz_const_eq
        nlinarith [hz_const_eq]
      have hz_proj_norm : ‖x - P z‖ = ‖x - p‖ := by
        nlinarith [hz_proj_sq_eq, norm_nonneg (x - P z), norm_nonneg (x - p)]
      have hz_proj_eq : (P z : E) = p := by
        exact metricProjection_eq_of_norm_eq_norm_sub_metricProjection
          (C := C) (hC_nonempty := hC_nonempty) (hC_complete := hC_complete)
          (hC_convex := hC_convex) x (P z) (P z).2
          (by simpa [p] using hz_proj_norm)
      calc
        z = lineMap x (P z) (lam / (lam + 1)) := hz_line
        _ = lineMap x p (lam / (lam + 1)) := by rw [hz_proj_eq]
        _ = yStar := by rfl

end

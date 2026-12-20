/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Normalize

public import ReasLib.Analysis.InnerProductSpace.MetricProjection
public import ReasLib.Analysis.Normed.ClosedBall
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Linear functionals and projection on closed balls

The supremum of the functional `y ↦ inner ℝ x y` on the closed unit ball
is `‖x‖` and is attained by `NormedSpace.normalize x`. The nearest point
in a closed ball of nonnegative radius is obtained by radial truncation
toward its center. For a positive-radius ball centered at zero, the radial
clipping map is firmly nonexpansive and `1`-Lipschitz.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 6.
-/

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `y` lies in the closed unit ball of a real inner product space, then
`inner ℝ x y` is bounded above by `‖x‖`. -/
theorem real_inner_le_norm_of_mem_closedUnitBall (x y : E)
    (hy : y ∈ Metric.closedBall (0 : E) 1) :
    inner ℝ x y ≤ ‖x‖ := by
  calc
    inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    _ ≤ ‖x‖ * 1 :=
      mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hy) (norm_nonneg _)
    _ = ‖x‖ := mul_one _

/-- The normalized vector `NormedSpace.normalize x = ‖x‖⁻¹ • x` attains
the value `‖x‖` under the real inner product map `y ↦ inner ℝ x y`. -/
theorem real_inner_normalize_right (x : E) :
    inner ℝ x (NormedSpace.normalize x) = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx, NormedSpace.normalize]
  · calc
      inner ℝ x (NormedSpace.normalize x) = ‖x‖⁻¹ * inner ℝ x x := by
        rw [NormedSpace.normalize, real_inner_smul_right]
      _ = ‖x‖⁻¹ * ‖x‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
      _ = ‖x‖ := by
        rw [pow_two, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx), one_mul]

/-- The supremum of `y ↦ inner ℝ x y` over the closed unit ball of a real inner
product space is `‖x‖`. -/
theorem sSup_real_inner_closedUnitBall_eq_norm (x : E) :
    sSup ((fun y : E ↦ inner ℝ x y) '' Metric.closedBall (0 : E) 1) = ‖x‖ := by
  let s : Set ℝ := (fun y : E ↦ inner ℝ x y) '' Metric.closedBall (0 : E) 1
  have hs_nonempty : s.Nonempty := by
    refine ⟨0, ?_⟩
    refine ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩
    simp
  have hs_bdd : BddAbove s := by
    refine ⟨‖x‖, ?_⟩
    rintro z ⟨y, hy, rfl⟩
    exact real_inner_le_norm_of_mem_closedUnitBall x y hy
  refine le_antisymm (csSup_le hs_nonempty ?_) (le_csSup hs_bdd ?_)
  · rintro z ⟨y, hy, rfl⟩
    exact real_inner_le_norm_of_mem_closedUnitBall x y hy
  · refine ⟨NormedSpace.normalize x, ?_, real_inner_normalize_right x⟩
    refine mem_closedBall_zero_iff.2 ?_
    by_cases hx : x = 0
    · simp [hx, NormedSpace.normalize]
    · exact le_of_eq (NormedSpace.norm_normalize hx)

/-- In a real inner-product space, the nearest points in a closed ball of
nonnegative radius form the singleton given by radial truncation toward the center.
The formula fixes points already in the ball. -/
lemma projection_mapping_closedBall_eq_singleton_radialRetraction
    (c x : E) (r : ℝ) (hr : 0 ≤ r) :
    P[Metric.closedBall c r] x = {c + (r / max ‖x - c‖ r) • (x - c)} := by
  by_cases hx : ‖x - c‖ ≤ r
  · have hp_eq : c + (r / max ‖x - c‖ r) • (x - c) = x := by
      by_cases hxc : x = c
      · simp [hxc]
      · have hr_pos : 0 < r := by
          have hnorm_pos : 0 < ‖x - c‖ := by
            exact norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
          linarith
        rw [max_eq_right hx, div_self (show r ≠ 0 by linarith), one_smul]
        have hcancel : c + (x - c) = x := by
          abel_nf
        exact hcancel
    have hp_proj : x ∈ P[Metric.closedBall c r] x := by
      -- Inside the ball, the base point already minimizes the distance to itself.
      rw [mem_projection_mapping_iff, isMinOn_iff]
      refine ⟨?_, ?_⟩
      · simpa [Metric.mem_closedBall, dist_eq_norm, dist_comm, norm_sub_rev] using hx
      · intro y hy
        simp
    have hsub :
        (P[Metric.closedBall c r] x).Subsingleton :=
      projection_mapping_subsingleton (Metric.closedBall c r) (convex_closedBall c r) x
    simpa [hp_eq] using hsub.eq_singleton_of_mem hp_proj
  · have hx' : r < ‖x - c‖ := by
      exact lt_of_not_ge hx
    have hmax : max ‖x - c‖ r = ‖x - c‖ := by
      exact max_eq_left (le_of_lt hx')
    have hp_proj : c + (r / ‖x - c‖) • (x - c) ∈ P[Metric.closedBall c r] x := by
      -- Outside the ball, the radial truncation is feasible and dominates every other feasible
      -- competitor by the triangle inequality comparison with the center.
      rw [mem_projection_mapping_iff, isMinOn_iff]
      refine ⟨radial_retraction_mem_closedBall_of_lt_norm c x r hr hx', ?_⟩
      intro y hy
      simpa [norm_sub_rev] using
        radial_retraction_distance_le_of_mem_closedBall c x y r hr hy hx'
    have hsub :
        (P[Metric.closedBall c r] x).Subsingleton :=
      projection_mapping_subsingleton (Metric.closedBall c r) (convex_closedBall c r) x
    simpa [hmax] using hsub.eq_singleton_of_mem hp_proj

/-- Radial clipping is exactly the singleton projection onto the closed
ball of radius `μ`. -/
theorem projection_mapping_closedBall_eq_singleton_radial_ball_clip (μ : PosReal) (x : E) :
    P[Metric.closedBall (0 : E) μ] x = {radial_ball_clip μ x} := by
  -- Reuse the closed-ball projection owner formula and rewrite its radial retraction.
  rw [projection_mapping_closedBall_eq_singleton_radialRetraction (c := (0 : E)) (x := x)
      (r := μ) (by exact le_of_lt μ.2)]
  simp [radial_ball_clip_eq_radial_retraction, sub_zero]

/-- The radial clipping map satisfies the firm nonexpansive inequality
for closed-ball projections. -/
theorem radial_ball_clip_firmly_nonexpansive (μ : PosReal) (x y : E) :
    inner ℝ (radial_ball_clip μ x - radial_ball_clip μ y) (x - y) ≥
      ‖radial_ball_clip μ x - radial_ball_clip μ y‖ ^ (2 : ℕ) := by
  apply norm_sq_le_inner_of_mem_projection_mapping (convex_closedBall (0 : E) (μ : ℝ))
  · rw [projection_mapping_closedBall_eq_singleton_radial_ball_clip]
    simp
  · rw [projection_mapping_closedBall_eq_singleton_radial_ball_clip]
    simp

/-- Radial clipping is `1`-Lipschitz. -/
theorem radial_ball_clip_nonexpansive (μ : PosReal) :
    LipschitzWith 1 (radial_ball_clip μ : E → E) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  have hfirm := radial_ball_clip_firmly_nonexpansive (E := E) μ x y
  by_cases hzero : radial_ball_clip μ x = radial_ball_clip μ y
  · simp [hzero]
  · have hnorm_sq_le :
        ‖radial_ball_clip μ x - radial_ball_clip μ y‖ ^ (2 : ℕ) ≤
          ‖radial_ball_clip μ x - radial_ball_clip μ y‖ * ‖x - y‖ := by
      have hinner_le :
          inner ℝ (radial_ball_clip μ x - radial_ball_clip μ y) (x - y) ≤
            ‖radial_ball_clip μ x - radial_ball_clip μ y‖ * ‖x - y‖ :=
        real_inner_le_norm _ _
      exact hfirm.trans hinner_le
    have hnorm_pos : 0 < ‖radial_ball_clip μ x - radial_ball_clip μ y‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hzero)
    rw [pow_two] at hnorm_sq_le
    simpa [mul_assoc] using le_of_mul_le_mul_left hnorm_sq_le hnorm_pos

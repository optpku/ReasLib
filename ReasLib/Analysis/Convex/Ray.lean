/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Short steps along reflected rays

In real normed spaces, sufficiently small positive steps in both signs of a
direction stay in a neighborhood of the base point. For two base points and
directions, the lemmas give a common radius and allow steps in `(0, 1]` to be
chosen jointly or separately.

If a convex set contains a base point and a point reached by a nonnegative
step along a ray, it contains every point reached by a shorter nonnegative
step along that ray.
-/

public section

open scoped Topology

/-- Two neighborhoods in real normed spaces contain both signed ray points in their respective
directions for every positive step below a common positive radius. -/
theorem exists_pos_radius_mem_reflected_rays
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E} {v : F} {C : Set E} {D : Set F}
    (hC : C ∈ 𝓝 u) (hD : D ∈ 𝓝 v) (du : E) (dv : F) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t : ℝ, 0 < t → t < ρ →
      u + t • du ∈ C ∧ u - t • du ∈ C ∧ v + t • dv ∈ D ∧ v - t • dv ∈ D := by
  have hCPlus : (fun t : ℝ => u + t • du) ⁻¹' C ∈ 𝓝 (0 : ℝ) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
      (by simpa using hC)
  have hCMinus : (fun t : ℝ => u - t • du) ⁻¹' C ∈ 𝓝 (0 : ℝ) :=
    (continuous_const.sub (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
      (by simpa using hC)
  have hDPlus : (fun t : ℝ => v + t • dv) ⁻¹' D ∈ 𝓝 (0 : ℝ) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
      (by simpa using hD)
  have hDMinus : (fun t : ℝ => v - t • dv) ⁻¹' D ∈ 𝓝 (0 : ℝ) :=
    (continuous_const.sub (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
      (by simpa using hD)
  obtain ⟨ρ, hρ, hball⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem hCPlus
      (Filter.inter_mem hCMinus (Filter.inter_mem hDPlus hDMinus)))
  refine ⟨ρ, hρ, fun t ht htρ => ?_⟩
  have htBall : t ∈ Metric.ball (0 : ℝ) ρ := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht] using htρ
  exact hball htBall

/-- A single step in `(0, 1]` keeps both reflected ray pairs inside their respective open
neighborhoods. -/
theorem exists_common_step_mem_reflected_neighborhoods
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u x : E} {v y : F}
    {C0 : Set E} {D0 : Set F}
    (hC0open : IsOpen C0) (huC0 : u ∈ C0)
    (hD0open : IsOpen D0) (hvD0 : v ∈ D0) :
    ∃ r : ℝ,
      0 < r ∧ r ≤ 1 ∧
        u + r • (x - u) ∈ C0 ∧
        u - r • (x - u) ∈ C0 ∧
        v + r • (y - v) ∈ D0 ∧
        v - r • (y - v) ∈ D0 := by
  obtain ⟨ρ, hρ, hsteps⟩ :=
    exists_pos_radius_mem_reflected_rays (hC0open.mem_nhds huC0) (hD0open.mem_nhds hvD0)
      (x - u) (y - v)
  let r : ℝ := min 1 (ρ / 2)
  have hr : 0 < r := lt_min zero_lt_one (div_pos hρ zero_lt_two)
  have hrρ : r < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  exact ⟨r, hr, min_le_left _ _, hsteps r hr hrρ⟩

/-- Two open neighborhoods admit positive step sizes at most one for their respective
reflected ray pairs. -/
theorem exists_separate_steps_mem_reflected_neighborhoods
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u x : E} {v y : F}
    {C0 : Set E} {D0 : Set F}
    (hC0open : IsOpen C0) (huC0 : u ∈ C0)
    (hD0open : IsOpen D0) (hvD0 : v ∈ D0) :
    ∃ s t : ℝ,
      0 < s ∧ s ≤ 1 ∧ 0 < t ∧ t ≤ 1 ∧
        u + s • (x - u) ∈ C0 ∧
        u - s • (x - u) ∈ C0 ∧
        v + t • (y - v) ∈ D0 ∧
        v - t • (y - v) ∈ D0 := by
  obtain ⟨r, hr, hrOne, hmem⟩ :=
    exists_common_step_mem_reflected_neighborhoods (x := x) (y := y)
      hC0open huC0 hD0open hvD0
  exact ⟨r, r, hr, hrOne, hr, hrOne, hmem⟩

/-- A convex set containing the base and a nonnegative step along a ray contains every
point at a nonnegative step no greater than that step. -/
theorem Convex.add_smul_mem_of_le_step
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} {u d : E} {r s : ℝ}
    (hCconv : Convex ℝ C) (hu : u ∈ C) (hRay : u + r • d ∈ C)
    (hr_nonneg : 0 ≤ r) (hs_nonneg : 0 ≤ s) (hs_le : s ≤ r) :
    u + s • d ∈ C := by
  by_cases hr0 : r = 0
  · have hs0 : s = 0 := le_antisymm (by simpa [hr0] using hs_le) hs_nonneg
    simpa [hs0] using hu
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
    have ht : s / r ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs_nonneg hr_nonneg, (div_le_one hr_pos).mpr hs_le⟩
    simpa only [smul_smul, div_mul_cancel₀ _ hr0] using hCconv.add_smul_mem hu hRay ht

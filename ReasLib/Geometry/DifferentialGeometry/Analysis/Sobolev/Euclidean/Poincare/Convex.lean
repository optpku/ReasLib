/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Sobolev.Convex
import ReasLib.MeasureTheory.Measure.Haar.Radial
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.UnitBallApproximationCore.Approximation
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.Poincare
import ReasLib.MeasureTheory.Function.LpSpace.Average

noncomputable section

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology Pointwise

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem integral_integral_norm_sub_sq_le_of_convex
    {Ω : Set E} (hΩ : MeasurableSet Ω) (hbΩ : Bornology.IsBounded Ω)
    (hcΩ : Convex ℝ Ω) {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    {D : ℝ} (hdiam : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ D) :
    (∫ x in Ω, ∫ y in Ω, ‖u x - u y‖ ^ 2) ≤
      (2 : ℝ) ^ d * D ^ 2 * volume.real Ω * ∫ z in Ω, ‖fderiv ℝ u z‖ ^ 2 := by
  have h := hu.integral_integral_norm_sub_sq_le_of_convex volume hΩ hbΩ hcΩ hdiam
  rw [finrank_euclideanSpace_fin] at h
  refine h.trans ?_
  gcongr
  exact lineMapIntegralFactor_le d

theorem integral_norm_sub_average_sq_le_of_convex
    {Ω : Set E} (hΩ : MeasurableSet Ω) (hbΩ : Bornology.IsBounded Ω)
    (hcΩ : Convex ℝ Ω) {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    {D : ℝ} (hdiam : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ D) :
    (∫ x in Ω, ‖u x - ⨍ y in Ω, u y‖ ^ 2) ≤
      (2 : ℝ) ^ d * D ^ 2 * ∫ z in Ω, ‖fderiv ℝ u z‖ ^ 2 := by
  have h := hu.integral_norm_sub_average_sq_le_of_convex volume hΩ hbΩ hcΩ hdiam
  rw [finrank_euclideanSpace_fin] at h
  refine h.trans ?_
  gcongr
  exact half_lineMapIntegralFactor_le d

theorem integral_norm_sub_average_sq_le_diam_of_convex
    {Ω : Set E} (hΩ : MeasurableSet Ω) (hbΩ : Bornology.IsBounded Ω)
    (hcΩ : Convex ℝ Ω) {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    (∫ x in Ω, ‖u x - ⨍ y in Ω, u y‖ ^ 2) ≤
      (2 : ℝ) ^ d * Metric.diam Ω ^ 2 * ∫ z in Ω, ‖fderiv ℝ u z‖ ^ 2 := by
  apply integral_norm_sub_average_sq_le_of_convex hΩ hbΩ hcΩ hu
  intro x hx y hy
  simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hbΩ hx hy

end DifferentialGeometry.Analysis.Sobolev

end

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal ContDiff Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem integral_sub_average_sq_le_of_convex_subset_unitBall_posdim
    [NeZero d] {S : Set E} (hS : MeasurableSet S) (hconv : Convex ℝ S)
    (hsub : S ⊆ Metric.ball (0 : E) 1) {u : E → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    {D : ℝ} (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ D) :
    (∫ x in S, (u x - ⨍ y in S, u y) ^ 2) ≤
      lineMapIntegralFactor d / 2 * D ^ 2 * ∫ x in S, ‖hu.weakGrad x‖ ^ 2 := by
  let μ := volume.restrict S
  have hSb : Bornology.IsBounded S := Metric.isBounded_ball.subset hsub
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hSb.measure_lt_top.ne
  obtain ⟨φ, hφ, hφc, hval, hder⟩ := DeGiorgi.exists_smooth_W12_approx_on_unitBall hu
  obtain ⟨h, k⟩ := hu.tendstoInLp_of_approximation hφ hφc hval hder
  have hm := Measure.restrict_mono_set volume hsub
  have hvar := (h.mono_measure hm).sub_average.integral_sq
  have hgrad := (k.mono_measure hm).integral_norm_sq
  simp only [norm_gradient_eq_norm_fderiv] at hgrad
  apply le_of_tendsto_of_tendsto hvar (hgrad.const_mul (lineMapIntegralFactor d / 2 * D ^ 2))
  apply Eventually.of_forall
  intro n
  simpa only [Real.norm_eq_abs, sq_abs, finrank_euclideanSpace_fin] using
    ((hφ n).of_le (m := 1) (by simp)).integral_norm_sub_average_sq_le_of_convex
      volume hS hSb hconv hdiam

theorem integral_sub_average_sq_le_lineMapFactor
    {S : Set E} (hS : MeasurableSet S) (hconv : Convex ℝ S)
    (hsub : S ⊆ Metric.ball (0 : E) 1) {u : E → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    {D : ℝ} (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ D) :
    (∫ x in S, (u x - ⨍ y in S, u y) ^ 2) ≤
      lineMapIntegralFactor d / 2 * D ^ 2 * ∫ x in S, ‖hu.weakGrad x‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have heq : u = fun _ => u 0 := funext fun x => congrArg u (Subsingleton.elim x 0)
    have huc : ContDiff ℝ 1 u := by rw [heq]; exact contDiff_const
    have h := huc.integral_norm_sub_average_sq_le_of_convex volume hS
      (Metric.isBounded_ball.subset hsub) hconv hdiam
    have hd0 (x : EuclideanSpace ℝ (Fin 0)) : fderiv ℝ u x = 0 := by
      rw [heq]
      exact fderiv_const_apply _
    simp only [hd0, ContinuousLinearMap.opNorm_zero, zero_pow (by decide : 2 ≠ 0),
      integral_zero, mul_zero, Real.norm_eq_abs, sq_abs] at h
    exact h.trans (by rw [lineMapIntegralFactor_zero]; positivity)
  · let _ : NeZero d := ⟨hd.ne'⟩
    exact integral_sub_average_sq_le_of_convex_subset_unitBall_posdim hS hconv hsub hu hdiam

theorem integral_norm_sub_average_sq_le_lineMapFactor
    {ι : Type*} [Fintype ι] {S : Set E} (hS : MeasurableSet S) (hconv : Convex ℝ S)
    (hsub : S ⊆ Metric.ball (0 : E) 1) {u : E → EuclideanSpace ℝ ι}
    (hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) (Metric.ball (0 : E) 1))
    {D : ℝ} (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ D) :
    (∫ x in S, ‖u x - ⨍ y in S, u y‖ ^ 2) ≤
      lineMapIntegralFactor d / 2 * D ^ 2 * ∑ i, ∫ x in S, ‖(hu i).weakGrad x‖ ^ 2 := by
  classical
  let μ := volume.restrict S
  have hSb : Bornology.IsBounded S := Metric.isBounded_ball.subset hsub
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hSb.measure_lt_top.ne
  have hm (i : ι) : MemLp (fun x => u x i) 2 μ :=
    (hu i).memLp.mono_measure (Measure.restrict_mono_set volume hsub)
  have hum : MemLp u 2 μ := MemLp.of_eval_piLp hm
  rw [hum.integral_norm_sub_average_sq_euclidean, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    integral_sub_average_sq_le_lineMapFactor hS hconv hsub (hu i) hdiam

theorem integral_sub_average_sq_le_of_convex_subset_unitBall
    {S : Set E} (hS : MeasurableSet S) (hconv : Convex ℝ S)
    (hsub : S ⊆ Metric.ball (0 : E) 1) {u : E → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    {D : ℝ} (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ D) :
    (∫ x in S, (u x - ⨍ y in S, u y) ^ 2) ≤
      (2 : ℝ) ^ d * D ^ 2 * ∫ x in S, ‖hu.weakGrad x‖ ^ 2 := by
  refine (integral_sub_average_sq_le_lineMapFactor hS hconv hsub hu hdiam).trans ?_
  gcongr
  exact half_lineMapIntegralFactor_le d

theorem integral_norm_sub_average_sq_le_of_convex_subset_unitBall
    {ι : Type*} [Fintype ι] {S : Set E} (hS : MeasurableSet S) (hconv : Convex ℝ S)
    (hsub : S ⊆ Metric.ball (0 : E) 1) {u : E → EuclideanSpace ℝ ι}
    (hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) (Metric.ball (0 : E) 1))
    {D : ℝ} (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ D) :
    (∫ x in S, ‖u x - ⨍ y in S, u y‖ ^ 2) ≤
      (2 : ℝ) ^ d * D ^ 2 * ∑ i, ∫ x in S, ‖(hu i).weakGrad x‖ ^ 2 := by
  refine (integral_norm_sub_average_sq_le_lineMapFactor hS hconv hsub hu hdiam).trans ?_
  gcongr
  exact half_lineMapIntegralFactor_le d

private theorem norm_sub_le_of_mem_inter_ball {x₀ : E} {r : ℝ} :
    ∀ x ∈ Metric.ball (0 : E) 1 ∩ Metric.ball x₀ r, ∀ y ∈ Metric.ball (0 : E) 1 ∩ Metric.ball x₀ r,
      ‖x - y‖ ≤ 2 * r := by
  intro x hx y hy
  simpa only [dist_eq_norm] using
    (Metric.mem_ball.mp (Metric.ball_subset_ball_two_mul_of_mem hy.2 hx.2)).le

theorem integral_norm_sub_average_sq_inter_ball_le_weakGrad
    {ι : Type*} [Fintype ι] {u : E → EuclideanSpace ℝ ι}
    (hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) (Metric.ball (0 : E) 1))
    (x₀ : E) (r : ℝ) :
    (∫ x in Metric.ball (0 : E) 1 ∩ Metric.ball x₀ r,
      ‖u x - ⨍ y in Metric.ball (0 : E) 1 ∩ Metric.ball x₀ r, u y‖ ^ 2) ≤
      (2 : ℝ) ^ (d + 2) * r ^ 2 *
        ∑ i, ∫ x in Metric.ball (0 : E) 1 ∩ Metric.ball x₀ r, ‖(hu i).weakGrad x‖ ^ 2 := by
  have h := integral_norm_sub_average_sq_le_of_convex_subset_unitBall
    (measurableSet_ball.inter measurableSet_ball)
    ((convex_ball (0 : E) 1).inter (convex_ball x₀ r)) inter_subset_left hu
    norm_sub_le_of_mem_inter_ball
  have hc : (2 : ℝ) ^ d * (2 * r) ^ 2 = (2 : ℝ) ^ (d + 2) * r ^ 2 := by
    rw [pow_add, mul_pow]
    ring
  simpa only [hc] using h

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The planar chord factor cancels the two from the variance identity. -/
theorem integral_sub_average_sq_inter_ball_le_weakGrad_plane {u : Plane → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u (Metric.ball (0 : Plane) 1))
    (x₀ : Plane) (r : ℝ) :
    (∫ x in Metric.ball (0 : Plane) 1 ∩ Metric.ball x₀ r,
      (u x - ⨍ y in Metric.ball (0 : Plane) 1 ∩ Metric.ball x₀ r, u y) ^ 2) ≤
      4 * r ^ 2 * ∫ x in Metric.ball (0 : Plane) 1 ∩ Metric.ball x₀ r, ‖hu.weakGrad x‖ ^ 2 := by
  have h := integral_sub_average_sq_le_lineMapFactor
    (measurableSet_ball.inter measurableSet_ball)
    ((convex_ball (0 : Plane) 1).inter (convex_ball x₀ r)) inter_subset_left hu
    norm_sub_le_of_mem_inter_ball
  norm_num [mul_pow] at h
  exact h

theorem integral_norm_sub_average_sq_inter_ball_le_weakGrad_plane
    {ι : Type*} [Fintype ι] {u : Plane → EuclideanSpace ℝ ι}
    (hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) (Metric.ball (0 : Plane) 1))
    (x₀ : Plane) (r : ℝ) :
    (∫ x in Metric.ball (0 : Plane) 1 ∩ Metric.ball x₀ r,
      ‖u x - ⨍ y in Metric.ball (0 : Plane) 1 ∩ Metric.ball x₀ r, u y‖ ^ 2) ≤
      4 * r ^ 2 *
        ∑ i, ∫ x in Metric.ball (0 : Plane) 1 ∩ Metric.ball x₀ r, ‖(hu i).weakGrad x‖ ^ 2 := by
  have h := integral_norm_sub_average_sq_le_lineMapFactor
    (measurableSet_ball.inter measurableSet_ball)
    ((convex_ball (0 : Plane) 1).inter (convex_ball x₀ r)) inter_subset_left hu
    norm_sub_le_of_mem_inter_ball
  norm_num [mul_pow] at h
  exact h

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

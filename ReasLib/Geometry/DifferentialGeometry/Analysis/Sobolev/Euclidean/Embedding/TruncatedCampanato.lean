/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Topology.MetricSpace.Holder
import ReasLib.MeasureTheory.Integral.Campanato
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Integral.AverageDifference
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.BallIntersection
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Poincare.Convex

noncomputable section

open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0 : E) 1

private theorem truncated_ball_lower_bound {x : E} (hx : x ∈ D)
    {R₀ : ℝ} (hR₀ : R₀ ≤ 1) :
    ∀ r ∈ Ioc (0 : ℝ) R₀, Real.pi / 4 * r ^ (2 : ℝ) ≤ volume.real (D ∩ ball x r) := by
  intro r hr
  rw [Real.rpow_two, div_mul_eq_mul_div]
  exact volume_real_ball_inter_ball_fin_two_lower_bound zero_lt_one
    (ball_subset_closedBall hx) hr.1 (by linarith [hr.2])

theorem tendsto_setAverage_truncated_ball_of_continuousAt
    {v : E → F} (hvm : MemLp v 2 (volume.restrict D))
    {x : E} (hx : x ∈ D) (hv : ContinuousAt v x)
    (rn : ℕ → ℝ) (hrn : ∀ n, 0 < rn n) (hrn1 : ∀ n, rn n ≤ 1)
    (hrlim : Tendsto rn atTop (𝓝 0)) :
    Tendsto (fun n => ⨍ y in D ∩ ball x (rn n), v y) atTop (𝓝 (v x)) := by
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi : IntegrableOn v D := hvm.integrable (by norm_num)
  refine hv.continuousWithinAt.tendsto_setAverage_inter_ball measurableSet_ball hrlim ?_
    (Eventually.of_forall fun _ => hi.mono_set inter_subset_left)
  exact Eventually.of_forall fun n =>
    (mul_pos (by positivity : 0 < Real.pi / 4) (Real.rpow_pos_of_pos (hrn n) _)).trans_le
      (truncated_ball_lower_bound hx le_rfl _ ⟨hrn n, hrn1 n⟩)

theorem norm_sub_setAverage_truncated_ball_le_of_variance_bound
    {v : E → F} (hvm : MemLp v 2 (volume.restrict D)) (hv : ContinuousOn v D)
    {V α R₀ : ℝ} (hV : 0 ≤ V) (hα : 0 < α) (hR₀ : R₀ ≤ 1)
    {x : E} (hx : x ∈ D)
    (hvar : ∀ r : ℝ, 0 < r → r ≤ R₀ →
      (∫ y in D ∩ ball x r, ‖v y - ⨍ z in D ∩ ball x r, v z‖ ^ 2) ≤
        V * r ^ (2 + 2 * α))
    {r : ℝ} (hr : 0 < r) (hrR₀ : r ≤ R₀) :
    ‖v x - ⨍ y in D ∩ ball x r, v y‖ ≤
      Real.sqrt (16 * V / Real.pi) * r ^ α / (1 - (1 / 2 : ℝ) ^ α) := by
  have h := (hv x hx).norm_sub_setAverage_le_of_campanato (p := 2)
    measurableSet_ball (by simpa using hvm) (by norm_num) hα (by positivity) hV
    (truncated_ball_lower_bound hx hR₀)
    (fun r hr => by simpa only [Real.rpow_two] using hvar r hr.1 hr.2)
    (r := r) ⟨hr, hrR₀⟩
  have he : (2 : ℝ) ^ (2 : ℝ) * V / (Real.pi / 4) = 16 * V / Real.pi := by
    rw [Real.rpow_two]
    ring
  rw [he, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h
  rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
  exact h

theorem exists_uniform_holder_bound_of_truncated_variance_bound
    {V α R₀ : ℝ} (hV : 0 ≤ V) (hα : 0 < α) (hR₀ : R₀ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : E → F,
      MemLp v 2 (volume.restrict D) → ContinuousOn v D →
      (∀ x ∈ closedBall (0 : E) 1, ∀ r : ℝ, 0 < r → r ≤ R₀ →
        (∫ y in D ∩ ball x r, ‖v y - ⨍ z in D ∩ ball x r, v z‖ ^ 2) ≤
          V * r ^ (2 + 2 * α)) →
      ∀ x ∈ D, ∀ y ∈ D, dist x y < R₀ / 2 →
        ‖v x - v y‖ ≤ C * (dist x y) ^ α := by
  obtain ⟨C, hC, h⟩ := MeasureTheory.exists_uniform_holder_bound_of_campanato F
    measurableSet_ball (p := 2) (by norm_num) hα (by positivity) hV
    (fun _ hx => truncated_ball_lower_bound hx hR₀)
  refine ⟨C, hC, fun v hvm hv hvar => h v (by simpa using hvm) hv ?_⟩
  intro x hx r hr
  simpa only [Real.rpow_two] using hvar x (ball_subset_closedBall hx) r hr.1 hr.2

theorem exists_local_holder_bound_of_truncated_variance_bound
    {v : E → F} (hvm : MemLp v 2 (volume.restrict D)) (hv : ContinuousOn v D)
    {V α R₀ : ℝ} (hV : 0 ≤ V) (hα : 0 < α) (hR₀ : R₀ ≤ 1)
    (hvar : ∀ x ∈ closedBall (0 : E) 1, ∀ r : ℝ, 0 < r → r ≤ R₀ →
      (∫ y in D ∩ ball x r, ‖v y - ⨍ z in D ∩ ball x r, v z‖ ^ 2) ≤
        V * r ^ (2 + 2 * α)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ D, ∀ y ∈ D, dist x y < R₀ / 2 →
      ‖v x - v y‖ ≤ C * (dist x y) ^ α := by
  obtain ⟨C, hC, h⟩ :=
    exists_uniform_holder_bound_of_truncated_variance_bound (F := F) hV hα hR₀
  exact ⟨C, hC, h v hvm hv hvar⟩

theorem uniformContinuousOn_of_truncated_variance_bound
    {v : E → F} (hvm : MemLp v 2 (volume.restrict D)) (hv : ContinuousOn v D)
    {V α R₀ : ℝ} (hV : 0 ≤ V) (hα : 0 < α) (hR₀ : 0 < R₀) (hR₀1 : R₀ ≤ 1)
    (hvar : ∀ x ∈ closedBall (0 : E) 1, ∀ r : ℝ, 0 < r → r ≤ R₀ →
      (∫ y in D ∩ ball x r, ‖v y - ⨍ z in D ∩ ball x r, v z‖ ^ 2) ≤
        V * r ^ (2 + 2 * α)) :
    UniformContinuousOn v D := by
  obtain ⟨C, _, hbound⟩ :=
    exists_local_holder_bound_of_truncated_variance_bound hvm hv hV hα hR₀1 hvar
  refine UniformContinuousOn.of_dist_le_rpow (C := C) hα (half_pos hR₀) ?_
  intro x hx y hy hxy
  rw [dist_eq_norm]
  exact hbound x hx y hy hxy

end DifferentialGeometry.Analysis

end

noncomputable section

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {ι : Type*} [Fintype ι]
local notation "F" => EuclideanSpace ℝ ι

theorem uniformContinuousOn_of_weak_gradient_power_bound_on_truncated_balls
    {v : E → F}
    (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) (ball (0 : E) 1))
    (hvc : ContinuousOn v (ball (0 : E) 1))
    {α C R₀ : ℝ} (hα : 0 < α) (hR₀ : 0 < R₀)
    (hpower : ∀ x ∈ closedBall (0 : E) 1, ∀ s : ℝ, 0 < s → s ≤ R₀ →
      (∫ y in ball (0 : E) 1 ∩ ball x s,
        ∑ j : Fin 2, ‖WithLp.toLp 2 (fun i => (hv i).weakGrad y j)‖ ^ 2) ≤
          C * s ^ (2 * α)) :
    UniformContinuousOn v (ball (0 : E) 1) := by
  have hC : 0 ≤ C := by
    have h := (integral_nonneg fun y =>
      Finset.sum_nonneg fun j _ => sq_nonneg
        ‖(WithLp.toLp 2 (fun i => (hv i).weakGrad y j) : F)‖).trans
      (hpower 0 (mem_closedBall_self zero_le_one) R₀ hR₀ le_rfl)
    nlinarith [Real.rpow_pos_of_pos hR₀ (2 * α)]
  have hvm : MemLp v 2 (volume.restrict (ball (0 : E) 1)) :=
    MemLp.of_eval_piLp fun i => (hv i).memLp
  apply DifferentialGeometry.Analysis.uniformContinuousOn_of_truncated_variance_bound
    hvm hvc (V := 4 * C) (mul_nonneg (by norm_num) hC) hα
    (lt_min hR₀ zero_lt_one) (min_le_right R₀ 1)
  intro x hx s hs hsR
  have hsum : (∑ i, ∫ y in ball (0 : E) 1 ∩ ball x s, ‖(hv i).weakGrad y‖ ^ 2) =
      ∫ y in ball (0 : E) 1 ∩ ball x s,
        ∑ j : Fin 2, ‖WithLp.toLp 2 (fun i => (hv i).weakGrad y j)‖ ^ 2 := by
    rw [← integral_finsetSum Finset.univ (fun i _ =>
      ((hv i).weakGrad_memLp.norm.integrable_sq).mono_measure
        (Measure.restrict_mono_set volume inter_subset_left))]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      simp only [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_comm]
  have hvar := integral_norm_sub_average_sq_inter_ball_le_weakGrad_plane hv x s
  rw [hsum] at hvar
  calc
    _ ≤ 4 * s ^ 2 * (∫ y in ball (0 : E) 1 ∩ ball x s,
        ∑ j : Fin 2, ‖WithLp.toLp 2 (fun i => (hv i).weakGrad y j)‖ ^ 2) := hvar
    _ ≤ 4 * s ^ 2 * (C * s ^ (2 * α)) :=
      mul_le_mul_of_nonneg_left (hpower x hx s hs (hsR.trans (min_le_left R₀ 1))) (by positivity)
    _ = (4 * C) * s ^ (2 + 2 * α) := by
      rw [Real.rpow_add hs, Real.rpow_two]
      ring

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

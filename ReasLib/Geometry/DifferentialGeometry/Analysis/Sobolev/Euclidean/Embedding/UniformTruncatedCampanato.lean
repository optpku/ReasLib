/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.TruncatedCampanato
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Poincare.Convex

section

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem exists_uniform_holder_bound_of_truncated_weak_gradient_power
    {A p δ : ℝ} (hA : 0 ≤ A) (hp : 0 < p) (hδ : δ ≤ 1) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ f : Plane → ℝ,
      ∀ hw : DeGiorgi.MemW1pWitness 2 f (ball (0 : Plane) 1),
      ContinuousOn f (ball (0 : Plane) 1) →
      (∀ x ∈ closedBall (0 : Plane) 1, ∀ s : ℝ, 0 < s → s ≤ δ →
        (∫ y in ball (0 : Plane) 1 ∩ ball x s, ‖hw.weakGrad y‖ ^ 2) ≤ A * s ^ p) →
      ∀ x ∈ ball (0 : Plane) 1, ∀ y ∈ ball (0 : Plane) 1, dist x y < δ / 2 →
        |f x - f y| ≤ H * (dist x y) ^ (p / 2) := by
  obtain ⟨H, hH, hbound⟩ :=
    DifferentialGeometry.Analysis.exists_uniform_holder_bound_of_truncated_variance_bound
    (F := ℝ) (V := 4 * A) (α := p / 2) (R₀ := δ) (by positivity) (half_pos hp) hδ
  refine ⟨H, hH, ?_⟩
  intro f hw hfc hgrad x hx y hy hxy
  have hvar : ∀ c ∈ closedBall (0 : Plane) 1, ∀ s : ℝ, 0 < s → s ≤ δ →
      (∫ z in ball (0 : Plane) 1 ∩ ball c s,
        ‖f z - ⨍ w in ball (0 : Plane) 1 ∩ ball c s, f w‖ ^ 2) ≤
        (4 * A) * s ^ (2 + 2 * (p / 2)) := by
    intro c hc s hs hsδ
    have hP := integral_sub_average_sq_inter_ball_le_weakGrad_plane hw c s
    have hg := hgrad c hc s hs hsδ
    simp only [Real.norm_eq_abs, sq_abs]
    calc
      _ ≤ 4 * s ^ 2 * ∫ z in ball (0 : Plane) 1 ∩ ball c s, ‖hw.weakGrad z‖ ^ 2 := hP
      _ ≤ 4 * s ^ 2 * (A * s ^ p) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by
        rw [show 2 + 2 * (p / 2) = 2 + p by ring, Real.rpow_add hs, Real.rpow_two]
        ring
  simpa only [Real.norm_eq_abs] using hbound f hw.memLp hfc hvar x hx y hy hxy

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

end

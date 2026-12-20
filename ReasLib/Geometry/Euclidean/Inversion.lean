/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import ReasLib.Analysis.Convex.Lipschitz.Piecewise

/-!
# Inversion outside a ball

Folding the complement of a closed ball into it by inversion gives a
nonexpansive retraction. The radius may be zero.
-/

public section

open Set Metric
open scoped NNReal

namespace EuclideanGeometry

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem lipschitzOnWith_inversion [MetricSpace P] [NormedAddTorsor E P]
    {c : P} {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith 1 (inversion c R) {x | R ≤ dist x c} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rcases hR.eq_or_lt with rfl | hr
  · simp
  change R ≤ dist x c at hx
  change R ≤ dist y c at hy
  have px := hr.trans_le hx
  have py := hr.trans_le hy
  rw [dist_inversion_inversion (dist_pos.mp px) (dist_pos.mp py), NNReal.coe_one, one_mul]
  exact mul_le_of_le_one_left dist_nonneg
    ((div_le_one (mul_pos px py)).mpr (by rw [sq]; exact mul_le_mul hx hy hR px.le))

/-- The identity inside the ball, sphere inversion outside. -/
noncomputable def ballInversion (c : E) (R : ℝ) (x : E) : E :=
  if dist x c ≤ R then x else inversion c R x

variable {c x : E} {R : ℝ}

theorem ballInversion_of_mem (h : x ∈ closedBall c R) : ballInversion c R x = x :=
  ite_eq_left (mem_closedBall.mp h)

theorem ballInversion_of_lt (h : R < dist x c) :
    ballInversion c R x = inversion c R x := ite_eq_right h.not_ge

theorem mapsTo_ballInversion (hR : 0 ≤ R) :
    MapsTo (ballInversion c R) univ (closedBall c R) := by
  intro x _
  by_cases hx : x ∈ closedBall c R
  · rwa [ballInversion_of_mem hx]
  have h := not_le.mp (mem_closedBall.not.mp hx)
  rw [ballInversion_of_lt h, mem_closedBall, dist_inversion_center]
  exact (div_le_iff₀ (hR.trans_lt h)).mpr (by rw [sq]; gcongr)

theorem lipschitzWith_ballInversion (hR : 0 ≤ R) :
    LipschitzWith 1 (ballInversion c R) := by
  classical
  have h := LipschitzWith.piecewise_closedBall
    (show LipschitzOnWith 1 id (closedBall c R) from fun _ _ => by simp)
    (lipschitzOnWith_inversion hR) (fun _ hx => (inversion_of_mem_sphere hx).symm)
  unfold ballInversion
  simpa only [max_self, Set.piecewise, mem_closedBall, id, ballInversion] using! h

end EuclideanGeometry

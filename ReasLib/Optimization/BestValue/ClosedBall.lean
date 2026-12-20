/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.MetricSpace.Lipschitz
public import ReasLib.Optimization.BestValue

/-!
# Best sampled values on a closed ball

When the center minimizes the objective on a closed ball of nonnegative
radius, its value equals the infimum over the ball. For an objective
that is Lipschitz on the ball, the pointwise gap above this infimum is
bounded by the Lipschitz constant times the distance to the center.
The same upper bound controls the best value in a sample prefix when
its last point lies in the ball.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 3.
-/

public section

namespace IsMinOn

variable {X : Type*} [PseudoMetricSpace X]

/-- If the radius is nonnegative and the center minimizes the objective on its closed ball,
the infimum of the objective image of the ball equals the objective value at the center. -/
theorem sInf_image_closedBall_eq
    {f : X → ℝ} {xStar : X} {R : ℝ}
    (hR : 0 ≤ R)
    (hxStar_opt : IsMinOn f (Metric.closedBall xStar R) xStar) :
    sInf (f '' Metric.closedBall xStar R) = f xStar := by
  have hcenter : xStar ∈ Metric.closedBall xStar R := Metric.mem_closedBall_self hR
  have hglb : IsGLB (f '' Metric.closedBall xStar R) (f xStar) :=
    IsMinOn.isGLB hcenter hxStar_opt
  exact hglb.csInf_eq ⟨f xStar, xStar, hcenter, rfl⟩

/-- If `f` is `M`-Lipschitz on a closed ball and minimized at its center, the objective gap
above the ball infimum at any point in the ball is bounded by `M` times its distance to
the center. -/
theorem closedBall_gap_le
    {f : X → ℝ} {xStar x : X} {R : ℝ} {M : NNReal}
    (hf_lipschitz : LipschitzOnWith M f (Metric.closedBall xStar R))
    (hxStar_opt : IsMinOn f (Metric.closedBall xStar R) xStar)
    (hx : x ∈ Metric.closedBall xStar R) :
    f x - sInf (f '' Metric.closedBall xStar R) ≤ (M : ℝ) * dist x xStar := by
  have hR : 0 ≤ R := le_trans dist_nonneg (Metric.mem_closedBall.mp hx)
  have hcenter : xStar ∈ Metric.closedBall xStar R := Metric.mem_closedBall_self hR
  rw [sInf_image_closedBall_eq hR hxStar_opt]
  exact sub_le_iff_le_add.mpr (by
    simpa only [add_comm] using hf_lipschitz.le_add_mul hx hcenter)

/-- If an `M`-Lipschitz objective is minimized at the center of a closed ball, and the last
sample in a prefix lies in that ball within distance `D` of the center, then the prefix
minimum exceeds the ball infimum by at most `M * D`. -/
theorem bestValue_gap_le_of_dist_le
    {f : X → ℝ} {xStar : X} {R D : ℝ} {M : NNReal} {xSeq : ℕ → X}
    (k : ℕ)
    (hf_lipschitz : LipschitzOnWith M f (Metric.closedBall xStar R))
    (hxStar_opt : IsMinOn f (Metric.closedBall xStar R) xStar)
    (hx : xSeq k ∈ Metric.closedBall xStar R)
    (hdist : dist (xSeq k) xStar ≤ D) :
    best_achieved_function_value f xSeq k - sInf (f '' Metric.closedBall xStar R) ≤
      (M : ℝ) * D := by
  calc
    _ ≤ f (xSeq k) - sInf (f '' Metric.closedBall xStar R) :=
      sub_le_sub_right (best_achieved_function_value_le_current f xSeq k) _
    _ ≤ (M : ℝ) * dist (xSeq k) xStar := closedBall_gap_le hf_lipschitz hxStar_opt hx
    _ ≤ (M : ℝ) * D := mul_le_mul_of_nonneg_left hdist M.2

end IsMinOn

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.NormalCone
public import ReasLib.Analysis.Normed.Dual

/-!
# Normal cone to the closed unit ball

In a finite-dimensional real normed space, a linear functional `y` belongs to the
normal cone of the closed unit ball at a point `x` of the ball exactly when
`dualNorm y ≤ y x`. The dual norm is attained on the ball, so this condition says
that `y` attains its maximum there at `x`. The normal cone is empty outside the ball.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 3.
-/

@[expose] public section

universe u

open Metric

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The normal cone of the closed unit ball consists of the algebraic linear functionals whose
dual norm is at most their value at the point when the point lies in the ball, and is empty
outside the ball. -/
theorem normal_cone_closed_unit_ball_eq_if_dualNorm_le_apply (x : E) :
    normal_cone (closedBall (0 : E) 1) x =
      if ‖x‖ ≤ 1 then { y : Module.Dual ℝ E | dualNorm y ≤ y x } else ∅ := by
  let B : Set E := closedBall (0 : E) 1
  by_cases hx : ‖x‖ ≤ 1
  · have hxB : x ∈ B := by
      simpa [B] using hx
    rw [ite_eq_left hx]
    ext y
    constructor
    · intro hy
      have hy' := (mem_normal_cone B hxB y).1 (by simpa [B] using hy)
      obtain ⟨z, hz, hdual⟩ := exists_dualNorm_eq_apply y
      calc
        dualNorm y = y z := hdual
        _ ≤ y x := by
          have hz' : y (z - x) ≤ 0 := hy' z (by simpa [B] using hz)
          exact sub_nonpos.mp (by simpa using hz')
    · intro hy
      refine (mem_normal_cone B hxB y).2 ?_
      intro z hz
      have hznorm : ‖z‖ ≤ 1 := by
        simpa [B] using hz
      have hdual_nonneg : 0 ≤ dualNorm y := by
        rw [dualNorm_eq_toContinuousLinearMap_norm]
        exact norm_nonneg _
      have hyz_le_dual : y z ≤ dualNorm y := by
        calc
          y z ≤ |y z| := le_abs_self _
          _ ≤ dualNorm y * ‖z‖ := abs_apply_le_dual_norm_mul_norm y z
          _ ≤ dualNorm y * 1 := by
            exact mul_le_mul_of_nonneg_left hznorm hdual_nonneg
          _ = dualNorm y := by simp
      have hyz_le_x : y z ≤ y x := hyz_le_dual.trans hy
      have : y z - y x ≤ 0 := sub_nonpos.mpr hyz_le_x
      simpa using this
  · have hxball : x ∉ closedBall (0 : E) 1 := by
      simpa using hx
    rw [normal_cone_eq_empty_of_not_mem (closedBall (0 : E) 1) hxball, ite_eq_right hx]

end

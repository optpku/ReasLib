/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Angles and orthogonal projections

For two unit vectors in a real inner product space, the sine of their unoriented angle
is the norm of the projection of either vector onto the orthogonal complement of the other.
-/

public section

namespace LinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/--
For unit vectors, the sine of their Euclidean angle is the norm of the orthogonal component of
one vector relative to the span of the other.
-/
theorem sin_angle_eq_norm_orthogonal_starProjection_span_singleton
    {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Real.sin (InnerProductGeometry.angle x y) =
      ‖((ℝ ∙ y)ᗮ.starProjection x : V)‖ := by
  let K : Submodule ℝ V := ℝ ∙ y
  have hx0 : x ≠ 0 := by
    intro h
    have hxnorm : ‖x‖ = 0 := by simp [h]
    linarith
  have hy0 : y ≠ 0 := by
    intro h
    have hynorm : ‖y‖ = 0 := by simp [h]
    linarith
  have hproj : K.starProjection x = (inner ℝ y x) • y := by
    simpa [K] using
      (Submodule.starProjection_unit_singleton (𝕜 := ℝ) (v := y) hy x)
  have hproj_sq : ‖K.starProjection x‖ ^ 2 = (inner ℝ x y) * (inner ℝ x y) := by
    rw [hproj, norm_smul, hy, mul_one, Real.norm_eq_abs, sq_abs]
    rw [real_inner_comm]
    ring
  have hpyth := K.norm_sq_eq_add_norm_sq_starProjection x
  have hcomp_sq :
      ‖Kᗮ.starProjection x‖ ^ 2 = 1 - (inner ℝ x y) * (inner ℝ x y) := by
    rw [hx] at hpyth
    nlinarith
  have hinnerx : inner ℝ x x = 1 := by
    rw [real_inner_self_eq_norm_mul_norm, hx]
    norm_num
  have hinnery : inner ℝ y y = 1 := by
    rw [real_inner_self_eq_norm_mul_norm, hy]
    norm_num
  rw [InnerProductGeometry.sin_angle hx0 hy0]
  rw [hinnerx, hinnery, one_mul, hx, hy, mul_one, div_one]
  rw [← hcomp_sq, Real.sqrt_sq (norm_nonneg _)]

end LinearMap

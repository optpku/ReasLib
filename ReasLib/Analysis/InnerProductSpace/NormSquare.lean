module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.Linarith

public section

namespace InnerProductSpace

open scoped InnerProductSpace

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The expanded parallelogram law in a real inner product space expresses the sum of the
squared norms of `x + y` and `x - y` as twice the squared norm of each vector, added together. -/
theorem norm_add_sq_add_norm_sub_sq (x y : H) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  simpa only [mul_add] using parallelogram_law_with_norm ℝ x y

/-- The real polarization identity expresses four times the inner product of `x` and `y`
as the difference between the squared norms of their sum and their difference. -/
theorem four_mul_real_inner_eq_norm_add_sq_sub_norm_sub_sq (x y : H) :
    4 * ⟪x, y⟫_ℝ = ‖x + y‖ ^ 2 - ‖x - y‖ ^ 2 := by
  have h_add := norm_add_sq_real x y
  have h_sub := norm_sub_sq_real x y
  nlinarith only [h_add, h_sub]

/-- Apollonius's identity in a real inner product space expresses the squared distance between
`x` and `y` as twice the sum of their squared distances to `z`, minus four times the squared
distance from `z` to their midpoint. -/
theorem norm_sub_sq_eq_midpoint_expansion (x y z : H) :
    ‖x - y‖ ^ 2 =
      2 * ‖z - x‖ ^ 2 + 2 * ‖z - y‖ ^ 2 - 4 * ‖z - midpoint ℝ x y‖ ^ 2 := by
  have h := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq z x y
  simp only [dist_eq_norm] at h
  linarith only [h]

end InnerProductSpace

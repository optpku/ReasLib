/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Squared-norm identities in real inner product spaces

The parallelogram and polarization identities relate squared norms of sums
and differences to inner products. Other identities expand squared distances
about a midpoint, under affine changes of variable, and under reflection.
A four-point identity turns an inequality between two sums of squared
distances into a sign condition on the inner product of two displacements.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapters 2 and 20.
-/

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

/-- Half the squared distance of the midpoint of a and b to g equals the
mean of the endpoint half-squared distances to g, minus ‖a - b‖² / 8. -/
theorem half_norm_sub_sq_midpoint (a b g : H) :
    ‖(1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b - g‖ ^ 2 / 2 =
      (‖a - g‖ ^ 2 / 2 + ‖b - g‖ ^ 2 / 2) / 2 - ‖a - b‖ ^ 2 / 8 := by
  have hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b - g =
      (1 / 2 : ℝ) • ((a - g) + (b - g)) := by module
  rw [hmid, norm_smul]
  norm_num only [Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  have h := parallelogram_law_with_norm ℝ (a - g) (b - g)
  have hsub : (a - g) - (b - g) = a - b := by abel
  rw [hsub] at h
  nlinarith

/-- For `α ∈ (0,1)`, the difference between `‖x‖²` and the squared norm of
`(1 - α⁻¹) • x + α⁻¹ • y`, scaled by `α²`, equals
`(2 * α - 1) * ‖x‖ ^ 2 + 2 * (1 - α) * ⟪x, y⟫_ℝ - ‖y‖ ^ 2`. -/
theorem sq_mul_norm_sq_sub_norm_sq_inv_affine_eq_inner
    (x y : H) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    α ^ 2 * (‖x‖ ^ 2 - ‖(1 - α⁻¹) • x + α⁻¹ • y‖ ^ 2) =
      (2 * α - 1) * ‖x‖ ^ 2 + 2 * (1 - α) * ⟪x, y⟫_ℝ - ‖y‖ ^ 2 := by
  have hα0 : α ≠ 0 := ne_of_gt hα.1
  have hnorm :
      ‖(1 - α⁻¹) • x + α⁻¹ • y‖ ^ 2 =
        (1 - α⁻¹) ^ 2 * ‖x‖ ^ 2 + 2 * ((1 - α⁻¹) * α⁻¹ * ⟪x, y⟫_ℝ) + (α⁻¹) ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hnorm]
  field_simp [hα0]
  ring

/-- For `α ∈ (0,1)`, the inverse-affine squared-norm gap scaled by `α²` equals
`2 * (1 - α) * ⟪x, y⟫_ℝ - (‖y‖ ^ 2 + (1 - 2 * α) * ‖x‖ ^ 2)`. -/
theorem sq_mul_norm_sq_sub_norm_sq_inv_affine_eq_inner_sub
    (x y : H) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    α ^ 2 * (‖x‖ ^ 2 - ‖(1 - α⁻¹) • x + α⁻¹ • y‖ ^ 2) =
      2 * (1 - α) * ⟪x, y⟫_ℝ - (‖y‖ ^ 2 + (1 - 2 * α) * ‖x‖ ^ 2) := by
  calc
    α ^ 2 * (‖x‖ ^ 2 - ‖(1 - α⁻¹) • x + α⁻¹ • y‖ ^ 2)
        = (2 * α - 1) * ‖x‖ ^ 2 + 2 * (1 - α) * ⟪x, y⟫_ℝ - ‖y‖ ^ 2 :=
          sq_mul_norm_sq_sub_norm_sq_inv_affine_eq_inner x y hα
    _ = 2 * (1 - α) * ⟪x, y⟫_ℝ - (‖y‖ ^ 2 + (1 - 2 * α) * ‖x‖ ^ 2) := by
      ring

/-- For `α ∈ (0,1)`, the inverse-affine squared-norm gap scaled by `α²` equals
`α * (‖x‖ ^ 2 - α⁻¹ * (1 - α) * ‖x - y‖ ^ 2 - ‖y‖ ^ 2)`. -/
theorem sq_mul_norm_sq_sub_norm_sq_inv_affine_eq_norm_sub
    (x y : H) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    α ^ 2 * (‖x‖ ^ 2 - ‖(1 - α⁻¹) • x + α⁻¹ • y‖ ^ 2) =
      α * (‖x‖ ^ 2 - α⁻¹ * (1 - α) * ‖x - y‖ ^ 2 - ‖y‖ ^ 2) := by
  have hα0 : α ≠ 0 := ne_of_gt hα.1
  calc
    α ^ 2 * (‖x‖ ^ 2 - ‖(1 - α⁻¹) • x + α⁻¹ • y‖ ^ 2)
        = (2 * α - 1) * ‖x‖ ^ 2 + 2 * (1 - α) * ⟪x, y⟫_ℝ - ‖y‖ ^ 2 :=
          sq_mul_norm_sq_sub_norm_sq_inv_affine_eq_inner x y hα
    _ = α * (‖x‖ ^ 2 - α⁻¹ * (1 - α) * ‖x - y‖ ^ 2 - ‖y‖ ^ 2) := by
      rw [norm_sub_sq_real]
      field_simp [hα0]
      ring

/-- The difference `‖x‖² - ‖2 • y - x‖²` for reflection about `y` equals
`4 * (⟪x, y⟫_ℝ - ‖y‖ ^ 2)`. -/
theorem norm_sq_sub_norm_sq_reflection_eq_four_mul_inner_sub_norm_sq
    (x y : H) :
    ‖x‖ ^ 2 - ‖(2 : ℝ) • y - x‖ ^ 2 = 4 * (⟪x, y⟫_ℝ - ‖y‖ ^ 2) := by
  rw [norm_sub_sq_real, real_inner_smul_left, real_inner_comm x y, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The difference `‖x‖² - ‖2 • y - x‖²` for reflection about `y` equals
`4 * ⟪x - y, y⟫_ℝ`. -/
theorem norm_sq_sub_norm_sq_reflection_eq_four_mul_inner_sub
    (x y : H) :
    ‖x‖ ^ 2 - ‖(2 : ℝ) • y - x‖ ^ 2 = 4 * ⟪x - y, y⟫_ℝ := by
  calc
    ‖x‖ ^ 2 - ‖(2 : ℝ) • y - x‖ ^ 2 = 4 * (⟪x, y⟫_ℝ - ‖y‖ ^ 2) :=
      norm_sq_sub_norm_sq_reflection_eq_four_mul_inner_sub_norm_sq x y
    _ = 4 * ⟪x - y, y⟫_ℝ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]

/-- The difference `‖x‖² - ‖2 • y - x‖²` for reflection about `y` equals
`2 * (‖x‖ ^ 2 - ‖x - y‖ ^ 2 - ‖y‖ ^ 2)`. -/
theorem norm_sq_sub_norm_sq_reflection_eq_two_mul_norm_sub
    (x y : H) :
    ‖x‖ ^ 2 - ‖(2 : ℝ) • y - x‖ ^ 2 =
      2 * (‖x‖ ^ 2 - ‖x - y‖ ^ 2 - ‖y‖ ^ 2) := by
  calc
    ‖x‖ ^ 2 - ‖(2 : ℝ) • y - x‖ ^ 2 = 4 * (⟪x, y⟫_ℝ - ‖y‖ ^ 2) :=
      norm_sq_sub_norm_sq_reflection_eq_four_mul_inner_sub_norm_sq x y
    _ = 2 * (‖x‖ ^ 2 - ‖x - y‖ ^ 2 - ‖y‖ ^ 2) := by
      rw [norm_sub_sq_real]
      ring

/-- In a real inner product space, the crossed sum of squared distances minus the uncrossed
sum equals twice the inner product of `x - y` and `u - v`. -/
theorem four_point_sq_norm_sub_eq_two_mul_inner (x u y v : H) :
    ‖y - u‖ ^ 2 + ‖x - v‖ ^ 2 - (‖x - u‖ ^ 2 + ‖y - v‖ ^ 2) =
      2 * ⟪x - y, u - v⟫_ℝ := by
  have hinner :
      ⟪x - y, u - v⟫_ℝ = ⟪x, u⟫_ℝ - ⟪x, v⟫_ℝ - ⟪y, u⟫_ℝ + ⟪y, v⟫_ℝ := by
    calc
      ⟪x - y, u - v⟫_ℝ = ⟪x, u - v⟫_ℝ - ⟪y, u - v⟫_ℝ := by
        rw [inner_sub_left]
      _ = (⟪x, u⟫_ℝ - ⟪x, v⟫_ℝ) - (⟪y, u⟫_ℝ - ⟪y, v⟫_ℝ) := by
        rw [inner_sub_right, inner_sub_right]
      _ = ⟪x, u⟫_ℝ - ⟪x, v⟫_ℝ - ⟪y, u⟫_ℝ + ⟪y, v⟫_ℝ := by ring
  nlinarith [norm_sub_sq_real y u, norm_sub_sq_real x v, norm_sub_sq_real x u,
    norm_sub_sq_real y v, hinner]

end InnerProductSpace

namespace SetValuedOperator

open scoped InnerProductSpace

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The four-point squared-norm inequality holds exactly when the real inner product
of `x - y` and `u - v` is nonnegative. -/
theorem four_point_sq_norm_inequality_iff_inner_nonneg (x u y v : H) :
    0 ≤ ⟪x - y, u - v⟫_ℝ ↔
      ‖y - u‖ ^ 2 + ‖x - v‖ ^ 2 ≥ ‖x - u‖ ^ 2 + ‖y - v‖ ^ 2 := by
  have hnorm := InnerProductSpace.four_point_sq_norm_sub_eq_two_mul_inner x u y v
  constructor <;> intro h <;> linarith only [hnorm, h]

end SetValuedOperator

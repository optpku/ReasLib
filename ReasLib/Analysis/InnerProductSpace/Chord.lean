/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import ReasLib.Analysis.InnerProductSpace.RelativeError

/-! # Chord length and the angle between vectors -/

public section

namespace InnerProductGeometry

open Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}

/-- The squared difference of two vectors splits into radial and angular
parts. This identity still holds if either vector vanishes. -/
theorem norm_sub_sq_eq_norm_gap_sq_add_sin_sq (x y : E) :
    ‖x - y‖ ^ 2 = (‖x‖ - ‖y‖) ^ 2 +
      4 * ‖x‖ * ‖y‖ * sin (angle x y / 2) ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [InnerProductSpace.norm_sub_sq_eq_norm_gap_sq_add_angle_term x y hx hy, ← cos_angle]
  have h := cos_two_mul_eq_one_sub (angle x y / 2)
  rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h
  rw [h]
  ring

/-- Chord length on the unit sphere. -/
theorem norm_sub_eq_two_mul_sin_half_angle (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - y‖ = 2 * sin (angle x y / 2) := by
  have hn := angle_nonneg x y
  have hp := angle_le_pi x y
  have hs := Real.mul_le_sin (div_nonneg hn zero_le_two) (div_le_div_of_nonneg_right hp zero_le_two)
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two
    (le_trans (by positivity) hs))).mp
  rw [norm_sub_sq_eq_norm_gap_sq_add_sin_sq, hx, hy]
  ring

/-- The angle metric on the unit sphere is bounded by π/2 times chord length. -/
theorem angle_le_pi_div_two_mul_norm_sub (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    angle x y ≤ π / 2 * ‖x - y‖ := by
  rw [norm_sub_eq_two_mul_sin_half_angle hx hy]
  have hs := Real.mul_le_sin (div_nonneg (angle_nonneg x y) zero_le_two) (div_le_div_of_nonneg_right (angle_le_pi x y) zero_le_two)
  calc
    _ = π / 2 * (2 * (2 / π * (angle x y / 2))) := by field_simp
    _ ≤ _ := by gcongr

theorem norm_sub_le_angle (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - y‖ ≤ angle x y := by
  rw [norm_sub_eq_two_mul_sin_half_angle hx hy]
  linarith [Real.sin_le (show 0 ≤ angle x y / 2 from div_nonneg (angle_nonneg x y) zero_le_two)]

end InnerProductGeometry

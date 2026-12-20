/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-! # Neumann bounds for the inverse in a complete normed ring

The norm of the identity need only be at most one. This allows the same
estimates for endomorphisms of trivial and nontrivial normed spaces.
-/

public section

namespace Ring

variable {R : Type*} [NormedRing R] [CompleteSpace R] {x y : R} {θ : ℝ}

theorem isUnit_of_norm_sub_one_lt_one (hx : ‖x - 1‖ < 1) : IsUnit x := by
  rw [norm_sub_rev] at hx
  simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one hx

theorem isUnit_one_add_of_norm_lt_one (hx : ‖x‖ < 1) : IsUnit (1 + x) :=
  isUnit_of_norm_sub_one_lt_one (by rwa [add_sub_cancel_left])

theorem norm_inverse_le_of_norm_sub_one_le (h1 : ‖(1 : R)‖ ≤ 1)
    (hθ : θ < 1) (hx : ‖x - 1‖ ≤ θ) :
    ‖Ring.inverse x‖ ≤ (1 - θ)⁻¹ := by
  rw [norm_sub_rev] at hx
  have hlt := hx.trans_lt hθ
  have h := tsum_geometric_le_of_norm_lt_one (1 - x) hlt
  rw [geom_series_eq_inverse _ hlt, sub_sub_cancel] at h
  refine h.trans ((add_le_of_nonpos_left (sub_nonpos.mpr h1)).trans ?_)
  simpa only [one_div] using one_div_le_one_div_of_le (sub_pos.mpr hθ) (sub_le_sub_left hx 1)

theorem norm_inverse_sub_one_le_of_norm_sub_one_le (h1 : ‖(1 : R)‖ ≤ 1)
    (hθ : θ < 1) (hx : ‖x - 1‖ ≤ θ) :
    ‖Ring.inverse x - 1‖ ≤ θ / (1 - θ) := by
  have hu := isUnit_of_norm_sub_one_lt_one (hx.trans_lt hθ)
  have h : Ring.inverse x - 1 = Ring.inverse x * (1 - x) := by
    rw [mul_sub, mul_one, Ring.inverse_mul_cancel _ hu]
  rw [h, div_eq_inv_mul]
  refine (norm_mul_le _ _).trans (mul_le_mul
    (norm_inverse_le_of_norm_sub_one_le h1 hθ hx) ?_ (norm_nonneg _) (inv_nonneg.mpr (sub_pos.mpr hθ).le))
  rwa [norm_sub_rev]

/-- The inverse is Lipschitz on every closed ball about one of radius less than one. -/
theorem norm_inverse_sub_inverse_le_of_norm_sub_one_le (h1 : ‖(1 : R)‖ ≤ 1)
    (hθ : θ < 1) (hx : ‖x - 1‖ ≤ θ) (hy : ‖y - 1‖ ≤ θ) :
    ‖Ring.inverse x - Ring.inverse y‖ ≤ ((1 - θ)⁻¹) ^ 2 * ‖x - y‖ := by
  have hu := isUnit_of_norm_sub_one_lt_one (hx.trans_lt hθ)
  have hv := isUnit_of_norm_sub_one_lt_one (hy.trans_lt hθ)
  have hpos : 0 ≤ (1 - θ)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hθ).le
  rw [Ring.inverse_sub_inverse (iff_of_true hu hv), norm_sub_rev x y,
    sq, mul_right_comm (1 - θ)⁻¹ (1 - θ)⁻¹ ‖y - x‖]
  refine (norm_mul_le _ _).trans (mul_le_mul ?_
    (norm_inverse_le_of_norm_sub_one_le h1 hθ hy) (norm_nonneg _)
    (mul_nonneg hpos (norm_nonneg _)))
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_inverse_le_of_norm_sub_one_le h1 hθ hx) (norm_nonneg _))

end Ring

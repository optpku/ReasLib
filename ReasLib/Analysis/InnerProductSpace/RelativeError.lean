/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative error and angles between vectors

A bound on `‖u - v‖ / ‖u‖` controls the inner product relative to `‖u‖²` and
bounds one minus the square of the normalized inner product. The squared distance
decomposes into a squared norm gap and a term measuring the angle between the
vectors. With positive inner product, bounds on the norm ratio and the angular
defect give a converse relative error bound.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*, Chapter 5.
-/

public section

namespace InnerProductSpace

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a nonzero vector `u` and `α < 1`, the relative distance bound
`‖u - v‖ ≤ α * ‖u‖` implies that the real inner product of `u` and `v` is positive. -/
theorem real_inner_pos_of_norm_sub_le
    (u v : E) (hu : u ≠ 0) (α : ℝ) (hα : α < 1) (hclose : ‖u - v‖ ≤ α * ‖u‖) :
    0 < ⟪u, v⟫_ℝ := by
  -- Decompose the norm square and bound the error term by Cauchy–Schwarz.
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hclose_lt : ‖u - v‖ < ‖u‖ :=
    hclose.trans_lt (by simpa only [one_mul] using mul_lt_mul_of_pos_right hα hu0)
  have herr : ⟪u, u - v⟫_ℝ < ‖u‖ ^ 2 :=
    (real_inner_le_norm u (u - v)).trans_lt
      (by simpa only [pow_two] using mul_lt_mul_of_pos_left hclose_lt hu0)
  have hrewrite : ‖u‖ ^ 2 = ⟪u, v⟫_ℝ + ⟪u, u - v⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← inner_add_right, add_comm v (u - v), sub_add_cancel]
  linarith only [hrewrite, herr]

/-- For nonzero vectors `u` and `v`, the defect of the squared normalized real inner
product from one is at most the squared relative distance `(‖u - v‖ / ‖u‖) ^ 2`. -/
theorem normalized_inner_defect_le_norm_sub_ratio_sq
    (u v : E) (hu : u ≠ 0) (hv : v ≠ 0) :
    1 - (⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)) ^ (2 : ℕ) ≤ (‖u - v‖ / ‖u‖) ^ (2 : ℕ) := by
  -- Clear the positive denominators and apply nonnegativity of a square.
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hden : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 := mul_pos (pow_pos hu0 _) (pow_pos hv0 _)
  calc
    1 - (⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)) ^ 2 =
        (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2) / (‖u‖ ^ 2 * ‖v‖ ^ 2) := by
          rw [div_pow, mul_pow, one_sub_div hden.ne']
    _ ≤ (‖u - v‖ ^ 2 * ‖v‖ ^ 2) / (‖u‖ ^ 2 * ‖v‖ ^ 2) := by
          apply (div_le_div_iff_of_pos_right hden).2
          rw [norm_sub_sq_real]
          nlinarith only [sq_nonneg (‖v‖ ^ 2 - ⟪u, v⟫_ℝ)]
    _ = (‖u - v‖ / ‖u‖) ^ 2 := by
          rw [div_pow]
          exact mul_div_mul_right _ _ (pow_ne_zero _ hv0.ne')

/-- For nonzero `u`, the relative distance bound `‖u - v‖ ≤ α * ‖u‖` bounds the defect
of the squared normalized real inner product from one by `α ^ 2`, including when `v = 0`. -/
theorem one_sub_sq_normalized_inner_le_of_norm_sub_le
    (u v : E) (hu : u ≠ 0) (α : ℝ) (hclose : ‖u - v‖ ≤ α * ‖u‖) :
    1 - (⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)) ^ (2 : ℕ) ≤ α ^ (2 : ℕ) := by
  -- Split off the degenerate `v = 0` case, because real division by zero is defined.
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  by_cases hv : v = 0
  · subst hv
    have halpha_ge_one : 1 ≤ α := by
      have hscaled : ‖u‖ ≤ α * ‖u‖ := by simpa using hclose
      simpa only [div_self hu0.ne'] using (div_le_iff₀ hu0).2 hscaled
    have hα0 : 0 ≤ α := le_trans zero_le_one halpha_ge_one
    have halpha_sq : (1 : ℝ) ^ (2 : ℕ) ≤ α ^ (2 : ℕ) := by
      exact (sq_le_sq₀ zero_le_one hα0).2 halpha_ge_one
    simpa using halpha_sq
  · have hα0 : 0 ≤ α := by
      have hscaled_nonneg : 0 ≤ α * ‖u‖ := le_trans (norm_nonneg (u - v)) hclose
      exact nonneg_of_mul_nonneg_left hscaled_nonneg hu0
    have hratio : ‖u - v‖ / ‖u‖ ≤ α := (div_le_iff₀ hu0).2 hclose
    have hratio_nonneg : 0 ≤ ‖u - v‖ / ‖u‖ := by positivity
    have hratio_sq : (‖u - v‖ / ‖u‖) ^ (2 : ℕ) ≤ α ^ (2 : ℕ) := by
      exact (sq_le_sq₀ hratio_nonneg hα0).2 hratio
    exact (normalized_inner_defect_le_norm_sub_ratio_sq u v hu hv).trans hratio_sq

/-- For nonzero vectors `u` and `v`, the squared distance is the squared norm gap plus
twice the product of their norms times the defect of their normalized real inner product from one. -/
theorem norm_sub_sq_eq_norm_gap_sq_add_angle_term
    (u v : E) (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖u - v‖ ^ (2 : ℕ) =
      (‖u‖ - ‖v‖) ^ (2 : ℕ) + 2 * ‖u‖ * ‖v‖ * (1 - ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)) := by
  -- This is the exact square decomposition used in the converse direction.
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  calc
    ‖u - v‖ ^ (2 : ℕ) = ‖u‖ ^ (2 : ℕ) - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ (2 : ℕ) := norm_sub_sq_real u v
    _ = (‖u‖ - ‖v‖) ^ (2 : ℕ) + 2 * ‖u‖ * ‖v‖ * (1 - ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)) := by
      field_simp [hu0.ne', hv0.ne']
      ring

/-- If the real inner product of `u` and `v` is positive, the norm ratio differs from
one by at most `α`, and one minus the squared normalized inner product is at most
`α ^ 2`, then `‖u - v‖ ≤ (3 * α) * ‖u‖`. -/
theorem norm_sub_le_three_mul_of_inner_pos_and_controls
    (u v : E) (α : ℝ) (hpos : 0 < ⟪u, v⟫_ℝ)
    (hnorm : |1 - ‖v‖ / ‖u‖| ≤ α)
    (hangle : 1 - (⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)) ^ (2 : ℕ) ≤ α ^ (2 : ℕ)) :
    ‖u - v‖ ≤ (3 * α) * ‖u‖ := by
  -- The converse follows from the norm-gap/angle decomposition and a case split on `α ≤ 1`.
  have hu : u ≠ 0 := by
    intro hu0
    simp [hu0] at hpos
  have hv : v ≠ 0 := by
    intro hv0
    simp [hv0] at hpos
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hα0 : 0 ≤ α := by
    exact (abs_nonneg _).trans hnorm
  have hratio : 1 - ‖v‖ / ‖u‖ = (‖u‖ - ‖v‖) / ‖u‖ := by
    field_simp [hu0.ne']
  have hgap_abs : |‖u‖ - ‖v‖| ≤ α * ‖u‖ := by
    have hdiv : |(‖u‖ - ‖v‖) / ‖u‖| ≤ α := by
      simpa [hratio] using hnorm
    rwa [abs_div, abs_of_pos hu0, div_le_iff₀ hu0] at hdiv
  have hv_le : ‖v‖ ≤ (1 + α) * ‖u‖ := by
    rcases abs_le.mp hnorm with ⟨hlow, _⟩
    have hdiv : ‖v‖ / ‖u‖ ≤ 1 + α := by
      linarith
    rwa [div_le_iff₀ hu0] at hdiv
  let ω : ℝ := ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)
  have hω_pos : 0 < ω := by
    dsimp [ω]
    exact div_pos hpos (mul_pos hu0 hv0)
  have hω_le_one : ω ≤ 1 := by
    have habs : |ω| ≤ 1 := by
      simpa [ω] using abs_real_inner_div_norm_mul_norm_le_one u v
    simpa [abs_of_nonneg hω_pos.le] using habs
  have hone_sub_nonneg : 0 ≤ 1 - ω := sub_nonneg.mpr hω_le_one
  have hone_sub : 1 - ω ≤ α ^ (2 : ℕ) := by
    have hωsq : 1 - ω ^ (2 : ℕ) ≤ α ^ (2 : ℕ) := by
      simpa [ω] using hangle
    have hfactor : 1 - ω ^ (2 : ℕ) = (1 - ω) * (1 + ω) := by
      ring
    have hmul : (1 - ω) * (1 + ω) ≤ α ^ (2 : ℕ) := by
      simpa [hfactor] using hωsq
    have hle : 1 - ω ≤ (1 - ω) * (1 + ω) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (show 1 ≤ 1 + ω by linarith) hone_sub_nonneg
    exact hle.trans hmul
  by_cases hα1 : α ≤ 1
  · have hgap_sq : (‖u‖ - ‖v‖) ^ (2 : ℕ) ≤ (α * ‖u‖) ^ (2 : ℕ) := by
      rw [sq_le_sq, abs_of_nonneg (mul_nonneg hα0 hu0.le)]
      exact hgap_abs
    have hv_le_two : ‖v‖ ≤ 2 * ‖u‖ :=
      hv_le.trans (mul_le_mul_of_nonneg_right (by linarith) hu0.le)
    have hangle_term :
        2 * ‖u‖ * ‖v‖ * (1 - ω) ≤ 4 * α ^ (2 : ℕ) * ‖u‖ ^ (2 : ℕ) := by
      have hfac₁ : 0 ≤ 2 * ‖u‖ * (1 - ω) :=
        mul_nonneg (by positivity) hone_sub_nonneg
      have hstep₁ :
          (2 * ‖u‖ * (1 - ω)) * ‖v‖ ≤ (2 * ‖u‖ * (1 - ω)) * (2 * ‖u‖) := by
        exact mul_le_mul_of_nonneg_left hv_le_two hfac₁
      have hfac₂ : 0 ≤ 2 * ‖u‖ * (2 * ‖u‖) := by positivity
      have hstep₂ :
          (2 * ‖u‖ * (2 * ‖u‖)) * (1 - ω) ≤ (2 * ‖u‖ * (2 * ‖u‖)) * (α ^ (2 : ℕ)) := by
        exact mul_le_mul_of_nonneg_left hone_sub hfac₂
      nlinarith only [hstep₁, hstep₂]
    have hsq : ‖u - v‖ ^ (2 : ℕ) ≤ ((3 * α) * ‖u‖) ^ (2 : ℕ) := by
      calc
        ‖u - v‖ ^ (2 : ℕ)
            = (‖u‖ - ‖v‖) ^ (2 : ℕ) + 2 * ‖u‖ * ‖v‖ * (1 - ω) := by
              simpa [ω] using norm_sub_sq_eq_norm_gap_sq_add_angle_term u v hu hv
        _ ≤ (α * ‖u‖) ^ (2 : ℕ) + 4 * α ^ (2 : ℕ) * ‖u‖ ^ (2 : ℕ) := by
              exact add_le_add hgap_sq hangle_term
        _ ≤ ((3 * α) * ‖u‖) ^ (2 : ℕ) := by
              nlinarith only [sq_nonneg (α * ‖u‖)]
    have hright_nonneg : 0 ≤ (3 * α) * ‖u‖ := by positivity
    exact (sq_le_sq₀ (norm_nonneg _) hright_nonneg).1 hsq
  · have hα_ge_one : 1 ≤ α := le_of_not_ge hα1
    have htriangle : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := by
      simpa [sub_eq_add_neg] using norm_add_le u (-v)
    have hsum : ‖u‖ + ‖v‖ ≤ ‖u‖ + (1 + α) * ‖u‖ :=
      add_le_add le_rfl hv_le
    have hscale := mul_le_mul_of_nonneg_right hα_ge_one hu0.le
    calc
      ‖u - v‖ ≤ ‖u‖ + ‖v‖ := htriangle
      _ ≤ ‖u‖ + (1 + α) * ‖u‖ := hsum
      _ ≤ (3 * α) * ‖u‖ := by linarith only [hscale]

/-- If `v` stays within `β * ‖u‖` of `u`, then the real inner product `⟪u, v⟫_ℝ`
lies between `(1 - β) * ‖u‖ ^ 2` and `(1 + β) * ‖u‖ ^ 2`. -/
theorem real_inner_bounds_of_norm_sub_le
    (u v : E) (β : ℝ) (hclose : ‖v - u‖ ≤ β * ‖u‖) :
    (1 - β) * ‖u‖ ^ 2 ≤ ⟪u, v⟫_ℝ ∧
      ⟪u, v⟫_ℝ ≤ (1 + β) * ‖u‖ ^ 2 := by
  -- Split `⟪u, v⟫` into the main norm square and the residual error term `⟪u, v - u⟫`.
  have hcs : |⟪u, v - u⟫_ℝ| ≤ ‖u‖ * ‖v - u‖ := abs_real_inner_le_norm u (v - u)
  have hmul : ‖u‖ * ‖v - u‖ ≤ β * ‖u‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hclose (norm_nonneg u)
    nlinarith
  have hupper_err : ⟪u, v - u⟫_ℝ ≤ β * ‖u‖ ^ 2 :=
    (abs_le.mp hcs).2.trans hmul
  have hlower_err : -β * ‖u‖ ^ 2 ≤ ⟪u, v - u⟫_ℝ := by
    have hleft : -(‖u‖ * ‖v - u‖) ≤ ⟪u, v - u⟫_ℝ := (abs_le.mp hcs).1
    have hneg : -(β * ‖u‖ ^ 2) ≤ -(‖u‖ * ‖v - u‖) := by
      linarith
    have : -β * ‖u‖ ^ 2 ≤ ⟪u, v - u⟫_ℝ := by
      nlinarith
    exact this
  have hrewrite : ⟪u, v⟫_ℝ = ⟪u, v - u⟫_ℝ + ‖u‖ ^ 2 := by
    calc
      ⟪u, v⟫_ℝ = ⟪u, v - u + u⟫_ℝ := by rw [sub_add_cancel]
      _ = ⟪u, v - u⟫_ℝ + ⟪u, u⟫_ℝ := by rw [inner_add_right]
      _ = ⟪u, v - u⟫_ℝ + ‖u‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
  constructor <;> nlinarith [hrewrite, hlower_err, hupper_err]

end InnerProductSpace

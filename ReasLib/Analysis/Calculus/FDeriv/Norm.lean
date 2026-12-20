/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fréchet derivative of the inner product space norm

In a real inner product space, the derivative of the norm at a nonzero
point `x` is the functional that pairs a displacement with the unit
vector in the direction of `x`. At any point `y`, the error of this
linearization is bounded in absolute value by `‖y - x‖² / (2 * ‖x‖)`.
-/

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The norm at a nonzero point admits the expected linearization by the
radial functional, with a quadratic remainder bound. -/
theorem norm_linearization_bound (x y : E) (hx : x ≠ 0) :
    ‖‖y‖ - ‖x‖
        - (InnerProductSpace.toDualMap ℝ E (((1 / ‖x‖ : ℝ) • x))) (y - x)‖ ≤
      (1 / (2 * ‖x‖ : ℝ)) * ‖y - x‖ ^ (2 : ℕ) := by
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm_le : (‖y‖ - ‖x‖) ^ (2 : ℕ) ≤ ‖y - x‖ ^ (2 : ℕ) := by
    -- The reverse triangle inequality bounds the scalar error term.
    have habs : |‖y‖ - ‖x‖| ≤ ‖y - x‖ := by
      simpa [norm_sub_rev] using abs_norm_sub_norm_le y x
    exact sq_le_sq.mpr <| by simpa using habs
  have htwo :
      2 * ‖x‖ * (‖y‖ - ‖x‖
          - (InnerProductSpace.toDualMap ℝ E (((1 / ‖x‖ : ℝ) • x))) (y - x)) =
        ‖y - x‖ ^ (2 : ℕ) - (‖y‖ - ‖x‖) ^ (2 : ℕ) := by
    -- Expanding `‖x + (y - x)‖²` isolates the quadratic remainder exactly.
    have hsquare :
        ‖y‖ ^ (2 : ℕ) = ‖x‖ ^ (2 : ℕ) + 2 * inner ℝ x (y - x) + ‖y - x‖ ^ (2 : ℕ) := by
      calc
        ‖y‖ ^ (2 : ℕ) = ‖x + (y - x)‖ ^ (2 : ℕ) := by
          congr 1
          abel_nf
        _ = ‖x‖ ^ (2 : ℕ) + 2 * inner ℝ x (y - x) + ‖y - x‖ ^ (2 : ℕ) := by
          simpa using norm_add_sq_real x (y - x)
    have hinner :
        (InnerProductSpace.toDualMap ℝ E (((1 / ‖x‖ : ℝ) • x))) (y - x) =
          (1 / ‖x‖ : ℝ) * inner ℝ x (y - x) := by
      simp
    rw [hinner]
    field_simp [hxnorm.ne']
    nlinarith [hsquare]
  have habs :
      |‖y - x‖ ^ (2 : ℕ) - (‖y‖ - ‖x‖) ^ (2 : ℕ)| ≤ ‖y - x‖ ^ (2 : ℕ) := by
    -- Both squared terms lie in `[0, ‖y - x‖²]`.
    rw [abs_sub_le_iff]
    constructor <;> nlinarith [sq_nonneg (‖y - x‖), sq_nonneg (‖y‖ - ‖x‖), hnorm_le]
  have hmain :
      |2 * ‖x‖ * (‖y‖ - ‖x‖
          - (InnerProductSpace.toDualMap ℝ E (((1 / ‖x‖ : ℝ) • x))) (y - x))| ≤
        ‖y - x‖ ^ (2 : ℕ) := by
    calc
      |2 * ‖x‖ * (‖y‖ - ‖x‖
          - (InnerProductSpace.toDualMap ℝ E (((1 / ‖x‖ : ℝ) • x))) (y - x))| =
          |‖y - x‖ ^ (2 : ℕ) - (‖y‖ - ‖x‖) ^ (2 : ℕ)| := by
            rw [htwo]
      _ ≤ ‖y - x‖ ^ (2 : ℕ) := habs
  have hpos : 0 < 2 * ‖x‖ := by positivity
  rw [Real.norm_eq_abs]
  rw [show (1 / (2 * ‖x‖ : ℝ)) * ‖y - x‖ ^ (2 : ℕ) = ‖y - x‖ ^ (2 : ℕ) / (2 * ‖x‖) by
    ring]
  exact (le_div_iff₀ hpos).2 <| by
    simpa [abs_mul, abs_of_pos hpos, mul_comm] using hmain

/-- Away from the origin, the norm has Fréchet derivative
`y ↦ ⟪x / ‖x‖, y⟫`. -/
theorem InnerProductSpace.hasFDerivAt_norm_of_ne_zero (x : E) (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖)
      (InnerProductSpace.toDualMap ℝ E (((1 / ‖x‖ : ℝ) • x))) x := by
  -- The quadratic remainder estimate implies the remainder is little-o of `y - x`.
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let δ : ℝ := 2 * ‖x‖ * c
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  have hy_lt : ‖y - x‖ < δ := by
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev, δ] using hy
  have hy_le : ‖y - x‖ ≤ 2 * ‖x‖ * c := by
    exact le_of_lt hy_lt
  have hbound := norm_linearization_bound x y hx
  have hsmall :
      (1 / (2 * ‖x‖ : ℝ)) * ‖y - x‖ ^ (2 : ℕ) ≤ c * ‖y - x‖ := by
    -- On a small ball, the quadratic error is dominated by `c ‖y - x‖`.
    have hdiv : ‖y - x‖ / (2 * ‖x‖) ≤ c := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * ‖x‖)]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hy_le
    calc
      (1 / (2 * ‖x‖ : ℝ)) * ‖y - x‖ ^ (2 : ℕ) = (‖y - x‖ / (2 * ‖x‖)) * ‖y - x‖ := by
        ring
      _ ≤ c * ‖y - x‖ := by
        exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
  exact le_trans hbound hsmall

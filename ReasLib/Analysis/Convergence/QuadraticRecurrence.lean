/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Contraction for a quadratic recurrence

A nonnegative step `b ≤ (1 - q + a) * a` with `0 ≤ a < q` contracts the
transformed error `t / (q - t)` by the factor `1 / (1 + q)`. The proof
derives `b ≤ a` from the recurrence and uses positivity of the denominators
to compare the transformed errors.
-/

public section

namespace Real

/-- A quadratic step `b ≤ (1 - q + a) * a` with `0 ≤ a < q` and `0 ≤ b`
contracts the gap transform `t ↦ t / (q - t)` by the factor `1 / (1 + q)`. -/
theorem div_gap_le_of_quadratic_step
    {a b q : ℝ}
    (_hq_nonneg : 0 ≤ q)
    (ha_nonneg : 0 ≤ a) (ha_lt : a < q)
    (hb_nonneg : 0 ≤ b)
    (hrec : b ≤ (1 - q + a) * a) :
    b / (q - b) ≤ (a / (q - a)) / (1 + q) := by
  have hq_pos : 0 < q := lt_of_le_of_lt ha_nonneg ha_lt
  have hone_add_q_pos : 0 < 1 + q := by
    nlinarith
  have hshift_nonneg : 0 ≤ 1 + q - a := by
    nlinarith
  have hshift_ge_one : 1 ≤ 1 + q - a := by
    nlinarith
  have hshift_rec : (1 + q - a) * b ≤ a := by
    -- Multiply the scaled recurrence by the positive complementary factor `1 + q - a`.
    have hmul := mul_le_mul_of_nonneg_left hrec hshift_nonneg
    have hprod_le_one : (1 + q - a) * (1 - q + a) ≤ 1 := by
      have hsq : 0 ≤ (q - a) ^ (2 : ℕ) := sq_nonneg (q - a)
      nlinarith
    have hmul_a := mul_le_mul_of_nonneg_right hprod_le_one ha_nonneg
    rw [one_mul] at hmul_a
    rw [← mul_assoc] at hmul
    exact hmul.trans hmul_a
  have hb_le_a : b ≤ a := by
    -- Because `1 + q - a ≥ 1`, the shifted bound already dominates `b`.
    have hb_le_shift : b ≤ (1 + q - a) * b := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hshift_ge_one hb_nonneg
    exact hb_le_shift.trans hshift_rec
  have hb_lt : b < q := lt_of_le_of_lt hb_le_a ha_lt
  have hqb_pos : 0 < q - b := sub_pos.mpr hb_lt
  have hqa_pos : 0 < q - a := sub_pos.mpr ha_lt
  have hcross : ((1 + q) * b) * (q - a) ≤ a * (q - b) := by
    -- Clearing denominators reduces the gap contraction to the shifted recurrence above.
    have hmul := mul_le_mul_of_nonneg_left hshift_rec hq_pos.le
    linarith only [hmul]
  have hdiv : ((1 + q) * b) / (q - b) ≤ a / (q - a) := by
    exact (div_le_div_iff₀ hqb_pos hqa_pos).2 hcross
  -- Divide by the positive factor `1 + q` to recover the desired one-step contraction.
  exact (le_div_iff₀ hone_add_q_pos).2 <| by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv

end Real

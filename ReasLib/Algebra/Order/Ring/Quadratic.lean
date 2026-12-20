/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team, ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds for real quadratic expressions

Completing the square bounds `r * a - r² / (2 * L)` above by
`L * a² / 2` when `L > 0`. If `t * A + t² * B` is nonnegative for
all sufficiently small positive `t` and `B ≥ 0`, then the linear
coefficient `A` is nonnegative.

For the normalized quadratic `1 - 2ct + At²`, completing the square gives
nonnegativity under `c² ≤ A`. Its endpoint values and coefficient inequalities
also give bounds by one, by a line, and by its value at one.
-/

public section

namespace Real

/-- Completing the square bounds `r * a - r² / (2L)` by `L * a² / 2` for positive `L`. -/
lemma mul_sub_scaled_sq_le (r a L : ℝ) (hL : 0 < L) :
    r * a - (1 / (2 * L)) * r ^ (2 : ℕ) ≤ (1 / 2 : ℝ) * L * a ^ (2 : ℕ) := by
  have h : 0 ≤ (r - L * a) ^ (2 : ℕ) := by
    simpa [pow_two] using (sq_nonneg (r - L * a))
  have hL' : L ≠ 0 := by linarith
  field_simp [hL']
  nlinarith [h]

/-- If `B ≥ 0` and `t * A + t² * B` is nonnegative for every positive `t` up to a positive
threshold, then the linear coefficient `A` is nonnegative. -/
lemma nonneg_of_nonneg_small_mul_add_sq_mul {A B t0 : ℝ}
    (hB : 0 ≤ B) (ht0 : 0 < t0)
    (hineq : ∀ t, 0 < t → t ≤ t0 → 0 ≤ t * A + t ^ (2 : ℕ) * B) :
    0 ≤ A := by
  by_contra hA
  have hAneg : A < 0 := lt_of_not_ge hA
  have hApos : 0 < -A := by linarith
  have hdenpos : 0 < 2 * B + 1 := by linarith [hB]
  let t : ℝ := min t0 ((-A) / (2 * B + 1))
  have htpos : 0 < t := by
    have hpos' : 0 < (-A) / (2 * B + 1) := div_pos hApos hdenpos
    have : 0 < min t0 ((-A) / (2 * B + 1)) := (lt_min_iff).2 ⟨ht0, hpos'⟩
    simpa [t] using this
  have htle : t ≤ t0 := by
    simp [t]
  have htle' : t ≤ (-A) / (2 * B + 1) := by
    simp [t]
  have hineq_t := hineq t htpos htle
  have ht_nonneg : 0 ≤ t := le_of_lt htpos
  have hpos_div : 0 ≤ (-A) / (2 * B + 1) := le_of_lt (div_pos hApos hdenpos)
  have hB_le : B ≤ (2 * B + 1) / 2 := by linarith
  have hmul1 :
      (-A) / (2 * B + 1) * B ≤ (-A) / (2 * B + 1) * ((2 * B + 1) / 2) :=
    mul_le_mul_of_nonneg_left hB_le hpos_div
  have hmul1' :
      (-A) / (2 * B + 1) * ((2 * B + 1) / 2) = (-A) / 2 := by
    have hdenpos' : (2 * B + 1) ≠ 0 := ne_of_gt hdenpos
    field_simp [hdenpos']
  have hmul1'' : (-A) / (2 * B + 1) * B ≤ (-A) / 2 := by
    simpa [hmul1'] using hmul1
  have hmul2 : t * B ≤ (-A) / 2 := by
    have hmul0 : t * B ≤ (-A) / (2 * B + 1) * B :=
      mul_le_mul_of_nonneg_right htle' hB
    exact hmul0.trans hmul1''
  have hmul3 : t ^ (2 : ℕ) * B ≤ t * ((-A) / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hmul2 ht_nonneg
    simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hmul
  have hlt : t * A + t ^ (2 : ℕ) * B < 0 := by
    have hle :
        t * A + t ^ (2 : ℕ) * B ≤ t * A + t * ((-A) / 2) := by
      simpa [add_comm, add_left_comm, add_assoc] using
        (add_le_add_left hmul3 (t * A))
    have hAhalf : A / 2 < 0 := by linarith [hAneg]
    have hlt' : t * A + t * ((-A) / 2) < 0 := by
      have : t * (A / 2) < 0 := mul_neg_of_pos_of_neg htpos hAhalf
      have hrewrite : t * A + t * ((-A) / 2) = t * (A / 2) := by
        ring
      simpa [hrewrite] using this
    exact lt_of_le_of_lt hle hlt'
  exact (not_le_of_gt hlt) hineq_t

/-- The normalized real quadratic `1 - 2ct + At²`. -/
@[expose] noncomputable def normalizedQuadratic (c A t : ℝ) : ℝ :=
  1 - 2 * c * t + A * t ^ 2

/-- Completing the square writes the normalized quadratic as `(1 - ct)² + (A - c²)t²`. -/
lemma normalizedQuadratic_eq_sq_add (c A t : ℝ) :
    normalizedQuadratic c A t = (1 - c * t) ^ 2 + (A - c ^ 2) * t ^ 2 := by
  simp only [normalizedQuadratic]
  ring

/-- The normalized quadratic has value one at zero for any coefficients. -/
lemma normalizedQuadratic_zero (c A : ℝ) : normalizedQuadratic c A 0 = 1 := by
  simp [normalizedQuadratic]

/-- The normalized quadratic has value `1 - 2c + A` at one for any coefficients. -/
lemma normalizedQuadratic_one (c A : ℝ) : normalizedQuadratic c A 1 = 1 - 2 * c + A := by
  simp [normalizedQuadratic]

variable {c A t : ℝ}

/-- If `c² ≤ A`, the completed-square expression is nonnegative at every real `t`. -/
lemma normalizedQuadratic_nonneg (hfeas : c ^ 2 ≤ A) (t : ℝ) :
    0 ≤ normalizedQuadratic c A t := by
  rw [normalizedQuadratic_eq_sq_add]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hfeas) (sq_nonneg _))

/-- If `c ≥ 0` and the value at one is at most one, the normalized quadratic is at most one
on `[0, 1]`. The endpoint bound gives `A ≤ 2c`. On this interval `At` is at most `A` for
`A ≥ 0` and at most zero for `A ≤ 0`. -/
lemma normalizedQuadratic_le_one (hc : 0 ≤ c) (hB : normalizedQuadratic c A 1 ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : normalizedQuadratic c A t ≤ 1 := by
  have hAc : A - 2 * c ≤ 0 := by
    rw [normalizedQuadratic_one] at hB
    linarith
  have hAt : A * t - 2 * c ≤ 0 := by
    rcases le_total 0 A with h | h
    · nlinarith [mul_le_of_le_one_right h ht1]
    · nlinarith [mul_nonneg ht0 (neg_nonneg.2 h)]
  simp only [normalizedQuadratic]
  nlinarith [mul_nonneg ht0 (neg_nonneg.2 hAt)]

/-- If `t ≥ 0` and `At ≤ c`, the normalized quadratic lies below the line `1 - ct`.
For `A > 0`, the coefficient inequality places `t` at or to the left of the vertex. -/
lemma normalizedQuadratic_le_chord (ht0 : 0 ≤ t) (ht : A * t ≤ c) :
    normalizedQuadratic c A t ≤ 1 - c * t := by
  simp only [normalizedQuadratic]
  nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht)]

/-- If `A ≥ 0`, `c ≤ At`, and `t ≤ 1`, the normalized quadratic at `t` is at most
its value at one. For `A > 0`, the coefficient inequality places `t` on the increasing
side of the vertex, including the vertex itself. -/
lemma normalizedQuadratic_le_at_one (hA : 0 ≤ A) (ht : c ≤ A * t) (ht1 : t ≤ 1) :
    normalizedQuadratic c A t ≤ normalizedQuadratic c A 1 := by
  have hkey : 0 ≤ A * (1 + t) - 2 * c := by nlinarith [ht, hA, ht1]
  simp only [normalizedQuadratic]
  nlinarith [mul_nonneg (sub_nonneg.2 ht1) hkey]

end Real

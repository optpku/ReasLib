/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Moments
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Bounds
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.IntegerMomentRecurrence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Low-degree bounds for the classical Sendov reduction

In degree seven, explicit coefficient evaluations give a polynomial moment bound.
The resulting numerical estimate is strictly less than one throughout the feasible range.
For degrees 10 and 11, the cubic moment at degree 10 and the prefactor at degree 11
give a strict bound on both degrees through a degree-eight Bernstein certificate.
-/

public section

namespace Sendov.Classical

open MeasureTheory

variable {α : ℝ}

/-- The real degree shift at degree seven is six. -/
lemma M_seven : M 7 = 6 := by norm_num [M]

/-- The squared-radius coefficient at degree seven is `1 - α / 3` for every real `α`. -/
lemma A_seven (α : ℝ) : A 7 α = 1 - α / 3 := by
  rw [A, M]
  push_cast
  ring

/-- At degree seven, `c 7 α` is `1 - α / 6 - α / (2 * (3 + α))` for every real `α`. -/
lemma c_seven (α : ℝ) : c 7 α = 1 - α / 6 - α / (2 * (3 + α)) := by
  rw [c, M]
  push_cast
  ring

/-- For nonnegative `α`, the degree-seven coefficient `c 7 α` is
`(18 - α ^ 2) / (6 * (3 + α))`. -/
lemma c_seven' (hα : 0 ≤ α) : c 7 α = (18 - α ^ 2) / (6 * (3 + α)) := by
  have h3 : (3 : ℝ) + α ≠ 0 := (three_add_pos hα).ne'
  rw [c_seven]
  field_simp
  ring

/-- Under `c 7 α ^ 2 ≤ A 7 α`, the half-integer tangent bound at exponent `1 + 1/2`
bounds the weighted integral on `[0, 1]` by the average of the first two weighted moments
of `Q 7 α`. Exact polynomial integration gives the displayed coefficient expression. -/
lemma integral_seven (hfeas : c 7 α ^ 2 ≤ A 7 α) :
    (∫ t in (0 : ℝ)..1, t ^ 3 * Q 7 α t ^ ((((7 : ℕ) : ℝ) - 4) / 2))
      ≤ 1 / 4 - 3 * c 7 α / 5 + (4 * c 7 α ^ 2 + 3 * A 7 α) / 12
        - 2 * c 7 α * A 7 α / 7 + A 7 α ^ 2 / 16 := by
  have hk : ((((7 : ℕ) : ℝ) - 4) / 2) = ((1 : ℕ) : ℝ) + 1 / 2 := by norm_num
  refine (integral_rpow_le hfeas 1 hk one_pos).trans (le_of_eq ?_)
  have hfun : (fun t : ℝ => t ^ 3 * (Q 7 α t ^ 1 * (Q 7 α t / (2 * 1) + 1 / 2)))
      = fun t : ℝ => 1 * t ^ 3 + (-3 * c 7 α) * t ^ 4
          + ((4 * c 7 α ^ 2 + 3 * A 7 α) / 2) * t ^ 5 + (-2 * c 7 α * A 7 α) * t ^ 6
          + (A 7 α ^ 2 / 2) * t ^ 7 := by
    funext t
    simp only [Q]
    ring
  rw [hfun, integral_poly7]
  ring

/-- For nonnegative `α` with `c 7 α ^ 2 ≤ A 7 α`, the degree-seven bound `R 7 α`
is at most the four elementary terms plus the explicit integral estimate multiplied by
`210 * A 7 α ^ 2 / (4 * (3 + α))`. -/
lemma R_seven_le (hα : 0 ≤ α) (hfeas : c 7 α ^ 2 ≤ A 7 α) :
    R 7 α ≤ 1 / 6 + 1 / (4 * (3 + α)) + 1 / 12 + 1 / (24 * (3 + α))
      + 210 * A 7 α ^ 2 / (4 * (3 + α))
        * (1 / 4 - 3 * c 7 α / 5 + (4 * c 7 α ^ 2 + 3 * A 7 α) / 12
          - 2 * c 7 α * A 7 α / 7 + A 7 α ^ 2 / 16) := by
  have h := R_le_of_integral_le (n := 7) (by norm_num) hα (integral_seven hfeas)
  rw [M_seven] at h
  push_cast at h
  exact h.trans (le_of_eq (by ring))

/-- In degree seven the classical Sendov numerical bound `R 7 α` is strictly less than
one whenever `α` is nonnegative and `c 7 α ^ 2 ≤ A 7 α`. -/
theorem finite_range_seven (hα : 0 ≤ α) (hfeas : c 7 α ^ 2 ≤ A 7 α) : R 7 α < 1 := by
  have h3 : (0 : ℝ) < 3 + α := three_add_pos hα
  have hle : α ≤ 3 := by
    have h := alpha_le_half_M (n := 7) (by norm_num) hfeas
    rw [M_seven] at h
    linarith
  have hR := R_seven_le hα hfeas
  have hid : 1 / 6 + 1 / (4 * (3 + α)) + 1 / 12 + 1 / (24 * (3 + α))
      + 210 * A 7 α ^ 2 / (4 * (3 + α))
        * (1 / 4 - 3 * c 7 α / 5 + (4 * c 7 α ^ 2 + 3 * A 7 α) / 12
          - 2 * c 7 α * A 7 α / 7 + A 7 α ^ 2 / 16)
      = 1 - (-5 * α ^ 6 - 222 * α ^ 5 - 2619 * α ^ 4 + 17388 * α ^ 3 + 19413 * α ^ 2
          - 5022 * α + 33291) / (2592 * (3 + α) ^ 3) := by
    rw [A_seven, c_seven' hα]
    field_simp
    ring
  rw [hid] at hR
  have hP : 0 < -5 * α ^ 6 - 222 * α ^ 5 - 2619 * α ^ 4 + 17388 * α ^ 3 + 19413 * α ^ 2
      - 5022 * α + 33291 := by
    nlinarith [mul_nonneg (pow_nonneg hα 3) (sub_nonneg.2 hle),
      mul_nonneg (pow_nonneg hα 4) (sub_nonneg.2 hle),
      mul_nonneg (pow_nonneg hα 5) (sub_nonneg.2 hle),
      sq_nonneg (19413 * α - 2511)]
  have : 0 < (-5 * α ^ 6 - 222 * α ^ 5 - 2619 * α ^ 4 + 17388 * α ^ 3 + 19413 * α ^ 2
      - 5022 * α + 33291) / (2592 * (3 + α) ^ 3) := div_pos hP (by positivity)
  linarith


namespace B10_11

open Polynomial.Int

private lemma M_lo : M 10 = 9 := by norm_num [M]

private lemma M_hi : M 11 = 10 := by norm_num [M]

private lemma A_lo (α : ℝ) : A 10 α = 1 - 2 * α / 9 := by rw [A, M]; push_cast; ring

private lemma A_hi (α : ℝ) : A 11 α = 1 - 2 * α / 10 := by rw [A, M]; push_cast; ring

private lemma c_lo {α : ℝ} (hα : 0 ≤ α) : c 10 α = (54 + 3 * α - 2 * α ^ 2) / (18 * (3 + α)) := by
  have h3 : (3 : ℝ) + α ≠ 0 := (three_add_pos hα).ne'
  rw [c, M]
  push_cast
  field_simp
  ring

/-- The degree-ten coefficient `c 10 α` is nonnegative for `0 ≤ α ≤ 5`. -/
private lemma c_lo_nonneg {α : ℝ} (hα : 0 ≤ α) (hU : α ≤ 5) : 0 ≤ c 10 α := by
  have h3 : (0 : ℝ) < 3 + α := three_add_pos hα
  rw [c_lo hα]
  apply div_nonneg _ (by positivity)
  nlinarith [mul_nonneg hα (sub_nonneg.2 hU), sq_nonneg α]

private def Lc : ℤ := 2520

private def betac : ℤ := 82590802561

set_option linter.style.longLine false in
private def tauc : ℤ :=
  484002949944962611058313401081496854475499965300896802417388157646295122586173254149900368313668004057389423899346929

/-- The integer coefficients, in ascending order, of the scaled cubic moment
numerator for the degree-ten Sendov quadratic. -/
private def Nmomc : List ℤ :=
  [472392, 1312200, 1971216, 3407184, 294192, 12096, 192]

set_option maxRecDepth 4000000 in
private theorem pev_Nmomc (α : ℝ) :
    horner α Nmomc = horner α (wsum Lc 0 (quadraticPower (gg0 10) (gg1 10) (gg2 10) 3)) := by
  refine pev_wsum_eq_of_packed (gg0 10) (gg1 10) (gg2 10) 3 10 Lc betac
    tauc Nmomc (by norm_num [betac]) (by norm_num [tauc]) ?_ ?_ ?_ ?_ ?_ ?_ α
  · refine rowZ_bound (gg0 10) (gg1 10) (gg2 10) 3 3 betac tauc
      (by norm_num [betac]) (by simp) (by simp) (by simp) ?_
    norm_num [gg0, gg1, gg2, l1, betac, tauc]
  · decide
  · refine wsum_bound (gg0 10) (gg1 10) (gg2 10) 3 Lc betac
      (by norm_num [Lc]) ?_
    norm_num [gg0, gg1, gg2, l1, Lc, betac]
  · decide
  · exact wsum_length_le Lc _ 0
      (qrow_entry_length_le (gg0 10) (gg1 10) (gg2 10) 3 (by simp) (by simp) (by simp) 3)
  · rfl

private theorem integral_lo (α : ℝ) (hα : 0 ≤ α) :
    (∫ t in (0 : ℝ)..1, t ^ 3 * Q 10 α t ^ 3)
      = horner α Nmomc / ((Lc : ℝ) * (2 * M 10 * (3 + α)) ^ 3) :=
  integral_moment_packed 10 3 (by norm_num) α hα Lc (by norm_num [Lc]) Nmomc
    (by decide) (pev_Nmomc α)

set_option maxHeartbeats 2000000 in
-- the degree-8 Bernstein identity exceeds the default budget
/-- The displayed degree-eight polynomial `P` is strictly positive on `[0, 5]`.
The scaled polynomial `5 ^ 8 * P α` is a positive linear combination of
`α ^ j * (5 - α) ^ (8 - j)` for `0 ≤ j ≤ 8`. -/
private lemma P_pos {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 5) :
    0 < 32349375 + 39180105 * α + 10086687 * α ^ 2
      - 24445935 * α ^ 3 + 11871036 * α ^ 4
      - 351846 * α ^ 5 - 81598 * α ^ 6 - 4664 * α ^ 7 - 88 * α ^ 8 := by
  have hu : (0 : ℝ) ≤ 5 - α := by linarith
  have h0 : (0 : ℝ) ≤ 32349375 * (5 - α) ^ 8 :=
    mul_nonneg (by norm_num) (pow_nonneg hu 8)
  have h1 : (0 : ℝ) ≤ 454695525 * α ^ 1 * (5 - α) ^ 7 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hα 1)) (pow_nonneg hu 7)
  have h2 : (0 : ℝ) ≤ 2529253350 * α ^ 2 * (5 - α) ^ 6 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hα 2)) (pow_nonneg hu 6)
  have h3 : (0 : ℝ) ≤ 4382737200 * α ^ 3 * (5 - α) ^ 5 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hα 3)) (pow_nonneg hu 5)
  have h4 : (0 : ℝ) ≤ 5044170375 * α ^ 4 * (5 - α) ^ 4 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hα 4)) (pow_nonneg hu 4)
  have h5 : (0 : ℝ) ≤ 11732079375 * α ^ 5 * (5 - α) ^ 3 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hα 5)) (pow_nonneg hu 3)
  have h6 : (0 : ℝ) ≤ 18187642400 * α ^ 6 * (5 - α) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hα 6)) (pow_nonneg hu 2)
  have h7 : (0 : ℝ) ≤ 11329113600 * α ^ 7 * (5 - α) ^ 1 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hα 7)) (pow_nonneg hu 1)
  have h8 : (0 : ℝ) ≤ 2070835200 * α ^ 8 :=
    mul_nonneg (by norm_num) (pow_nonneg hα 8)
  have hid : (5 : ℝ) ^ 8 * (32349375 + 39180105 * α + 10086687 * α ^ 2
      - 24445935 * α ^ 3 + 11871036 * α ^ 4
      - 351846 * α ^ 5 - 81598 * α ^ 6 - 4664 * α ^ 7 - 88 * α ^ 8)
      = 32349375 * (5 - α) ^ 8 + 454695525 * α ^ 1 * (5 - α) ^ 7 + 2529253350 * α ^ 2 * (5 - α) ^ 6
        + 4382737200 * α ^ 3 * (5 - α) ^ 5 + 5044170375 * α ^ 4 * (5 - α) ^ 4
        + 11732079375 * α ^ 5 * (5 - α) ^ 3 + 18187642400 * α ^ 6 * (5 - α) ^ 2
        + 11329113600 * α ^ 7 * (5 - α) ^ 1 + 2070835200 * α ^ 8 := by
    ring
  rcases le_total α (5 / (2 * 1)) with h | h
  · have hpos : (0 : ℝ) < 32349375 * (5 - α) ^ 8 :=
      mul_pos (by norm_num) (pow_pos (by linarith) 8)
    linarith
  · have hpos : (0 : ℝ) < 2070835200 * α ^ 8 :=
      mul_pos (by norm_num) (pow_pos (by linarith) 8)
    linarith

end B10_11

set_option maxHeartbeats 2000000 in
-- clearing denominators across the batch identity exceeds the default budget
/-- For `10 ≤ n ≤ 11` and `0 ≤ α ≤ 17`, the feasibility condition
`c n α ^ 2 ≤ A n α` implies that the classical Sendov numerical bound
`R n α` is strictly less than one. -/
theorem finite_range_ten_eleven {n : ℕ} (h0 : 10 ≤ n) (h1 : n ≤ 11) {α : ℝ}
    (hα : 0 ≤ α) (_hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) : R n α < 1 := by
  have h3 : (0 : ℝ) < 3 + α := three_add_pos hα
  have hMn := alpha_le_half_M (n := n) (by omega) hfeas
  -- feasibility caps α at M n / 2, which for a low batch is sharper than the ambient α ≤ 17
  have hUn : α ≤ 5 := by
    have hcast : ((n : ℕ) : ℝ) ≤ (11 : ℝ) := by exact_mod_cast h1
    have hMle : M n ≤ (11 : ℝ) - 1 := by simp only [M]; linarith
    linarith [_hα']
  have hb := R_le_batch (n₀ := 10) (n := n) (n₁ := 11) (by norm_num) h0 h1 hα
    (B10_11.c_lo_nonneg hα hUn) hfeas
  rw [show ((10 : ℕ) : ℝ) - 4 = 6 by norm_num] at hb
  rw [show (6 : ℝ) / 2 = ((3 : ℕ) : ℝ) by norm_num] at hb
  simp only [Real.rpow_natCast] at hb
  rw [B10_11.integral_lo α hα, B10_11.M_lo, B10_11.M_hi, B10_11.A_hi] at hb
  push_cast at hb
  have hid : (1 : ℝ) / 6 + 1 / (4 * (3 + α)) + 1 / (2 * 9) + 1 / (4 * 9 * (3 + α))
      + (1 - 2 * α / 10) ^ 2 * 11 * 10 * (11 - 2) / (4 * (3 + α))
        * (Polynomial.Int.horner α B10_11.Nmomc / ((B10_11.Lc : ℝ) * (2 * 9 * (3 + α)) ^ 3))
      = 1 - (32349375 + 39180105 * α + 10086687 * α ^ 2
          - 24445935 * α ^ 3 + 11871036 * α ^ 4
          - 351846 * α ^ 5 - 81598 * α ^ 6 - 4664 * α ^ 7 - 88 * α ^ 8) / (680400 * (3 + α) ^ 4) := by
    simp only [Polynomial.Int.horner_cons, Polynomial.Int.horner_nil, B10_11.Lc, B10_11.Nmomc]
    push_cast
    field_simp
    ring
  rw [hid] at hb
  have hP := B10_11.P_pos hα hUn
  have hq : 0 < (32349375 + 39180105 * α + 10086687 * α ^ 2
          - 24445935 * α ^ 3 + 11871036 * α ^ 4
          - 351846 * α ^ 5 - 81598 * α ^ 6 - 4664 * α ^ 7 - 88 * α ^ 8) / (680400 * (3 + α) ^ 4) := div_pos hP (by positivity)
  linarith

end Sendov.Classical

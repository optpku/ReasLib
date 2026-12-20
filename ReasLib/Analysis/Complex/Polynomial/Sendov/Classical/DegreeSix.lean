/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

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
# The classical Sendov bound at degree six

The first weighted moment and a quartic Bernstein certificate give a strict
bound throughout the feasible parameter interval.
-/

public section

namespace Sendov.Classical

open MeasureTheory

variable {α : ℝ}

namespace DegreeSix

open Polynomial.Int

private lemma M_lo : M 6 = 5 := by norm_num [M]

private lemma A_lo (α : ℝ) : A 6 α = 1 - 2 * α / 5 := by rw [A, M]; push_cast; ring

/-- The degree-six coefficient `c 6 α` is nonnegative for `0 ≤ α ≤ 5 / 2`. -/
private lemma c_lo_nonneg {α : ℝ} (hα : 0 ≤ α) (hU : α ≤ 5 / 2) : 0 ≤ c 6 α := by
  have hhalf : α ≤ M 6 / 2 := by simpa only [M_lo] using hU
  exact (c_pos_of_le_half_M (by norm_num) hα hhalf).le

private def Lc : ℤ := 60

private def betac : ℤ := 17041

private def tauc : ℤ := 23949621038340868125

/-- The ascending integer coefficients of the scaled first-moment numerator
for the degree-six Sendov quadratic. -/
private def Nmomc : List ℤ :=
  [30, 154, 8]

set_option maxRecDepth 4000000 in
private theorem pev_Nmomc (α : ℝ) :
    horner α Nmomc = horner α (wsum Lc 0 (quadraticPower (gg0 6) (gg1 6) (gg2 6) 1)) := by
  refine pev_wsum_eq_of_packed (gg0 6) (gg1 6) (gg2 6) 1 4 Lc betac
    tauc Nmomc (by norm_num [betac]) (by norm_num [tauc]) ?_ ?_ ?_ ?_ ?_ ?_ α
  · refine rowZ_bound (gg0 6) (gg1 6) (gg2 6) 1 3 betac tauc
      (by norm_num [betac]) (by simp) (by simp) (by simp) ?_
    norm_num [gg0, gg1, gg2, l1, betac, tauc]
  · decide
  · refine wsum_bound (gg0 6) (gg1 6) (gg2 6) 1 Lc betac
      (by norm_num [Lc]) ?_
    norm_num [gg0, gg1, gg2, l1, Lc, betac]
  · decide
  · exact wsum_length_le Lc _ 0
      (qrow_entry_length_le (gg0 6) (gg1 6) (gg2 6) 3 (by simp) (by simp) (by simp) 1)
  · rfl

private theorem integral_lo (α : ℝ) (hα : 0 ≤ α) :
    (∫ t in (0 : ℝ)..1, t ^ 3 * Q 6 α t ^ 1)
      = horner α Nmomc / ((Lc : ℝ) * (2 * M 6 * (3 + α)) ^ 1) :=
  integral_moment_packed 6 1 (by norm_num) α hα Lc (by norm_num [Lc]) Nmomc
    (by decide) (pev_Nmomc α)

set_option maxHeartbeats 2000000 in
-- the degree-4 Bernstein identity exceeds the default budget
/-- The displayed quartic `P` is strictly positive on `[0, 5 / 2]`.
The scaled polynomial `5 ^ 4 * P α` is a positive linear combination of
`α ^ j * (5 - 2 * α) ^ (4 - j)` for `0 ≤ j ≤ 4`. -/
private lemma P_pos {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 5 / 2) :
    0 < 1575 - 900 * α + 2345 * α ^ 2 - 342 * α ^ 3 - 24 * α ^ 4 := by
  have hu : (0 : ℝ) ≤ 5 - 2 * α := by linarith
  have h0 : (0 : ℝ) ≤ 1575 * (5 - 2 * α) ^ 4 :=
    mul_nonneg (by norm_num) (pow_nonneg hu 4)
  have h1 : (0 : ℝ) ≤ 8100 * α ^ 1 * (5 - 2 * α) ^ 3 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hα 1)) (pow_nonneg hu 3)
  have h2 : (0 : ℝ) ≤ 69425 * α ^ 2 * (5 - 2 * α) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hα 2)) (pow_nonneg hu 2)
  have h3 : (0 : ℝ) ≤ 188150 * α ^ 3 * (5 - 2 * α) ^ 1 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hα 3)) (pow_nonneg hu 1)
  have h4 : (0 : ℝ) ≤ 123200 * α ^ 4 :=
    mul_nonneg (by norm_num) (pow_nonneg hα 4)
  have hid : (5 : ℝ) ^ 4 * (1575 - 900 * α + 2345 * α ^ 2 - 342 * α ^ 3 - 24 * α ^ 4)
      = 1575 * (5 - 2 * α) ^ 4 + 8100 * α ^ 1 * (5 - 2 * α) ^ 3
        + 69425 * α ^ 2 * (5 - 2 * α) ^ 2 + 188150 * α ^ 3 * (5 - 2 * α) ^ 1
        + 123200 * α ^ 4 := by
    ring
  rcases le_total α (5 / (2 * 2)) with h | h
  · have hpos : (0 : ℝ) < 1575 * (5 - 2 * α) ^ 4 :=
      mul_pos (by norm_num) (pow_pos (by linarith) 4)
    linarith
  · have hpos : (0 : ℝ) < 123200 * α ^ 4 :=
      mul_pos (by norm_num) (pow_pos (by linarith) 4)
    linarith

end DegreeSix

set_option maxHeartbeats 2000000 in
-- clearing denominators across the batch identity exceeds the default budget
/-- For `6 ≤ n ≤ 6` and `0 ≤ α ≤ 17`, the feasibility condition
`c n α ^ 2 ≤ A n α` implies that the classical Sendov numerical bound
`R n α` is strictly less than one. -/
theorem finite_range_six {n : ℕ} (h0 : 6 ≤ n) (h1 : n ≤ 6) {α : ℝ}
    (hα : 0 ≤ α) (_hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) : R n α < 1 := by
  have h3 : (0 : ℝ) < 3 + α := three_add_pos hα
  have hn : n = 6 := le_antisymm h1 h0
  -- Feasibility at degree six sharpens the ambient parameter bound.
  have hUn : α ≤ 5 / 2 := by
    have hhalf := alpha_le_half_M (n := n) (by omega) hfeas
    simpa only [hn, DegreeSix.M_lo] using hhalf
  have hb := R_le_batch (n₀ := 6) (n := n) (n₁ := 6) (by norm_num) h0 h1 hα
    (DegreeSix.c_lo_nonneg hα hUn) hfeas
  rw [show ((6 : ℕ) : ℝ) - 4 = 2 by norm_num] at hb
  rw [show (2 : ℝ) / 2 = ((1 : ℕ) : ℝ) by norm_num] at hb
  simp only [Real.rpow_natCast] at hb
  rw [DegreeSix.integral_lo α hα, DegreeSix.M_lo, DegreeSix.A_lo] at hb
  push_cast at hb
  have hid : (1 : ℝ) / 6 + 1 / (4 * (3 + α)) + 1 / (2 * 5) + 1 / (4 * 5 * (3 + α))
      + (1 - 2 * α / 5) ^ 2 * 6 * 5 * (6 - 2) / (4 * (3 + α))
        * (Polynomial.Int.horner α DegreeSix.Nmomc /
            ((DegreeSix.Lc : ℝ) * (2 * 5 * (3 + α)) ^ 1))
      = 1 - (1575 - 900 * α + 2345 * α ^ 2 - 342 * α ^ 3 - 24 * α ^ 4) / (375 * (3 + α) ^ 2) := by
    simp only [DegreeSix.Lc, DegreeSix.Nmomc, Polynomial.Int.horner_cons,
      Polynomial.Int.horner_nil]
    push_cast
    field_simp
    ring
  rw [hid] at hb
  have hP := DegreeSix.P_pos hα hUn
  have hq : 0 < (1575 - 900 * α + 2345 * α ^ 2 - 342 * α ^ 3 - 24 * α ^ 4)
      / (375 * (3 + α) ^ 2) := div_pos hP (by positivity)
  linarith

end Sendov.Classical

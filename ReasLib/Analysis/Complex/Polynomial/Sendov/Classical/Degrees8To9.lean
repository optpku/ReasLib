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
# Packed Sendov bounds for degrees 8 and 9

The range-specific certificate establishes the strict classical bound.
-/

public section

namespace Sendov.Classical

variable {α : ℝ}

namespace B8_9

open Polynomial.Int

private lemma M_lo : M 8 = 7 := by norm_num [M]

private lemma M_hi : M 9 = 8 := by norm_num [M]

private lemma A_lo (α : ℝ) : A 8 α = 1 - 2 * α / 7 := by rw [A, M]; push_cast; ring

private lemma A_hi (α : ℝ) : A 9 α = 1 - 2 * α / 8 := by rw [A, M]; push_cast; ring

private lemma c_lo {α : ℝ} (hα : 0 ≤ α) : c 8 α = (42 + 1 * α - 2 * α ^ 2) / (14 * (3 + α)) := by
  have h3 : (3 : ℝ) + α ≠ 0 := (three_add_pos hα).ne'
  rw [c, M]
  push_cast
  field_simp
  ring

/-- The degree-eight coefficient `c 8 α` is nonnegative for `0 ≤ α ≤ 4`. -/
private lemma c_lo_nonneg {α : ℝ} (hα : 0 ≤ α) (hU : α ≤ 4) : 0 ≤ c 8 α := by
  have h3 : (0 : ℝ) < 3 + α := three_add_pos hα
  rw [c_lo hα]
  apply div_nonneg _ (by positivity)
  nlinarith [mul_nonneg hα (sub_nonneg.2 hU), sq_nonneg α]

private def Lc : ℤ := 840

private def betac : ℤ := 63228481

private def tauc : ℤ := 304104393583393026770083796931785379693060776623910754345993

/-- The integer coefficients, in ascending order, of the scaled second moment
numerator for the degree-eight Sendov quadratic. -/
private def Nmomc : List ℤ :=
  [5292, 15960, 40620, 3056, 80]

set_option maxRecDepth 4000000 in
private theorem pev_Nmomc (α : ℝ) :
    horner α Nmomc = horner α (wsum Lc 0 (quadraticPower (gg0 8) (gg1 8) (gg2 8) 2)) := by
  refine pev_wsum_eq_of_packed (gg0 8) (gg1 8) (gg2 8) 2 7 Lc betac
    tauc Nmomc (by norm_num [betac]) (by norm_num [tauc]) ?_ ?_ ?_ ?_ ?_ ?_ α
  · refine rowZ_bound (gg0 8) (gg1 8) (gg2 8) 2 3 betac tauc
      (by norm_num [betac]) (by simp) (by simp) (by simp) ?_
    norm_num [gg0, gg1, gg2, l1, betac, tauc]
  · decide
  · refine wsum_bound (gg0 8) (gg1 8) (gg2 8) 2 Lc betac
      (by norm_num [Lc]) ?_
    norm_num [gg0, gg1, gg2, l1, Lc, betac]
  · decide
  · exact wsum_length_le Lc _ 0
      (qrow_entry_length_le (gg0 8) (gg1 8) (gg2 8) 3 (by simp) (by simp) (by simp) 2)
  · rfl

private theorem integral_lo (α : ℝ) (hα : 0 ≤ α) :
    (∫ t in (0 : ℝ)..1, t ^ 3 * Q 8 α t ^ 2)
      = horner α Nmomc / ((Lc : ℝ) * (2 * M 8 * (3 + α)) ^ 2) :=
  integral_moment_packed 8 2 (by norm_num) α hα Lc (by norm_num [Lc]) Nmomc
    (by decide) (pev_Nmomc α)

set_option maxHeartbeats 2000000 in
-- the degree-6 Bernstein identity exceeds the default budget
/-- The displayed degree-six polynomial `P` is strictly positive on `[0, 4]`.
The scaled polynomial `4 ^ 6 * P α` is a positive linear combination of
`α ^ j * (4 - α) ^ (6 - j)` for `0 ≤ j ≤ 6`. -/
private lemma P_pos {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 4) :
    0 < 656208 + 407736 * α - 877827 * α ^ 2 + 621074 * α ^ 3
      - 39267 * α ^ 4 - 5436 * α ^ 5 - 180 * α ^ 6 := by
  have hu : (0 : ℝ) ≤ 4 - α := by linarith
  have h0 : (0 : ℝ) ≤ 656208 * (4 - α) ^ 6 :=
    mul_nonneg (by norm_num) (pow_nonneg hu 6)
  have h1 : (0 : ℝ) ≤ 5568192 * α ^ 1 * (4 - α) ^ 5 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hα 1)) (pow_nonneg hu 5)
  have h2 : (0 : ℝ) ≤ 3952608 * α ^ 2 * (4 - α) ^ 4 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hα 2)) (pow_nonneg hu 4)
  have h3 : (0 : ℝ) ≤ 13001408 * α ^ 3 * (4 - α) ^ 3 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hα 3)) (pow_nonneg hu 3)
  have h4 : (0 : ℝ) ≤ 51075024 * α ^ 4 * (4 - α) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hα 4)) (pow_nonneg hu 2)
  have h5 : (0 : ℝ) ≤ 49486080 * α ^ 5 * (4 - α) ^ 1 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hα 5)) (pow_nonneg hu 1)
  have h6 : (0 : ℝ) ≤ 11634560 * α ^ 6 :=
    mul_nonneg (by norm_num) (pow_nonneg hα 6)
  have hid : (4 : ℝ) ^ 6 * (656208 + 407736 * α - 877827 * α ^ 2 + 621074 * α ^ 3
      - 39267 * α ^ 4 - 5436 * α ^ 5 - 180 * α ^ 6)
      = 656208 * (4 - α) ^ 6 + 5568192 * α ^ 1 * (4 - α) ^ 5 + 3952608 * α ^ 2 * (4 - α) ^ 4
        + 13001408 * α ^ 3 * (4 - α) ^ 3 + 51075024 * α ^ 4 * (4 - α) ^ 2
        + 49486080 * α ^ 5 * (4 - α) ^ 1 + 11634560 * α ^ 6 := by
    ring
  rcases le_total α (4 / (2 * 1)) with h | h
  · have hpos : (0 : ℝ) < 656208 * (4 - α) ^ 6 :=
      mul_pos (by norm_num) (pow_pos (by linarith) 6)
    linarith
  · have hpos : (0 : ℝ) < 11634560 * α ^ 6 :=
      mul_pos (by norm_num) (pow_pos (by linarith) 6)
    linarith

end B8_9

set_option maxHeartbeats 2000000 in
-- clearing denominators across the batch identity exceeds the default budget
/-- For `8 ≤ n ≤ 9` and `0 ≤ α ≤ 17`, the feasibility condition
`c n α ^ 2 ≤ A n α` implies that the classical Sendov numerical bound
`R n α` is strictly less than one. -/
theorem finite_range_eight_nine {n : ℕ} (h0 : 8 ≤ n) (h1 : n ≤ 9) {α : ℝ}
    (hα : 0 ≤ α) (_hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) : R n α < 1 := by
  have h3 : (0 : ℝ) < 3 + α := three_add_pos hα
  have hMn := alpha_le_half_M (n := n) (by omega) hfeas
  -- feasibility caps α at M n / 2, which for a low batch is sharper than the ambient α ≤ 17
  have hUn : α ≤ 4 := by
    have hcast : ((n : ℕ) : ℝ) ≤ (9 : ℝ) := by exact_mod_cast h1
    have hMle : M n ≤ (9 : ℝ) - 1 := by simp only [M]; linarith
    linarith [_hα']
  have hb := R_le_batch (n₀ := 8) (n := n) (n₁ := 9) (by norm_num) h0 h1 hα
    (B8_9.c_lo_nonneg hα hUn) hfeas
  rw [show ((8 : ℕ) : ℝ) - 4 = 4 by norm_num] at hb
  rw [show (4 : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num] at hb
  simp only [Real.rpow_natCast] at hb
  rw [B8_9.integral_lo α hα, B8_9.M_lo, B8_9.M_hi, B8_9.A_hi] at hb
  push_cast at hb
  have hid : (1 : ℝ) / 6 + 1 / (4 * (3 + α)) + 1 / (2 * 7) + 1 / (4 * 7 * (3 + α))
      + (1 - 2 * α / 8) ^ 2 * 9 * 8 * (9 - 2) / (4 * (3 + α))
        * (Polynomial.Int.horner α B8_9.Nmomc / ((B8_9.Lc : ℝ) * (2 * 7 * (3 + α)) ^ 2))
      = 1 - (656208 + 407736 * α - 877827 * α ^ 2 + 621074 * α ^ 3
          - 39267 * α ^ 4 - 5436 * α ^ 5 - 180 * α ^ 6) / (47040 * (3 + α) ^ 3) := by
    simp only [Polynomial.Int.horner_cons, Polynomial.Int.horner_nil, B8_9.Lc, B8_9.Nmomc]
    push_cast
    field_simp
    ring
  rw [hid] at hb
  have hP := B8_9.P_pos hα hUn
  have hq : 0 < (656208 + 407736 * α - 877827 * α ^ 2 + 621074 * α ^ 3
      - 39267 * α ^ 4 - 5436 * α ^ 5 - 180 * α ^ 6) / (47040 * (3 + α) ^ 3) :=
    div_pos hP (by positivity)
  linarith

end Sendov.Classical

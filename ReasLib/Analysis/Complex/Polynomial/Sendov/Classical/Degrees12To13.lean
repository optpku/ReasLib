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

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Bounds
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.IntegerMomentRecurrence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Packed bounds for Sendov degrees 12 and 13

The packed moment and the Bernstein certificate give the strict bound over this degree range.
-/

-- Generated numerals cannot be wrapped, so the long-line linter is off in this file.
set_option linter.style.longLine false
set_option maxRecDepth 4000000

namespace Sendov.Classical

namespace B12_13

open Polynomial.Int

private lemma M_lo : M 12 = 11 := by norm_num [M]

private lemma M_hi : M 13 = 12 := by norm_num [M]

private lemma A_lo (α : ℝ) : A 12 α = 1 - 2 * α / 11 := by rw [A, M]; push_cast; ring

private lemma A_hi (α : ℝ) : A 13 α = 1 - 2 * α / 12 := by rw [A, M]; push_cast; ring

private lemma c_lo {α : ℝ} (hα : 0 ≤ α) : c 12 α = (66 + 5 * α - 2 * α ^ 2) / (22 * (3 + α)) := by
  have h3 : (3 : ℝ) + α ≠ 0 := (three_add_pos hα).ne'
  rw [c, M]
  push_cast
  field_simp
  ring

/-- The degree-12 coefficient `c 12 α` is nonnegative on `0 ≤ α ≤ 6`. -/
private lemma c_lo_nonneg {α : ℝ} (hα : 0 ≤ α) (hU : α ≤ 6) : 0 ≤ c 12 α := by
  have h3 : (0 : ℝ) < 3 + α := three_add_pos hα
  rw [c_lo hα]
  apply div_nonneg _ (by positivity)
  nlinarith [mul_nonneg hα (sub_nonneg.2 hU), sq_nonneg α]

private def Lc : ℤ := 27720

private def betac : ℤ := 538941732215041

private def tauc : ℤ := 6292050050870377734039180756234778163021074014036716599319294695000296491713270664825204672831809746575409998007435248501929604780211870392204795696401964180489810388769719091757577450834981070202288673

/-- The ascending integer coefficients of the scaled fourth-moment numerator at degree 12. -/
private def Nmomc : List ℤ :=
  [265646304, 754389504, 1044603648, 1046977536, 1399732528, 127959680, 6424320, 167936, 1792]

private theorem pev_Nmomc (α : ℝ) :
    horner α Nmomc = horner α (wsum Lc 0 (quadraticPower (gg0 12) (gg1 12) (gg2 12) 4)) := by
  refine pev_wsum_eq_of_packed (gg0 12) (gg1 12) (gg2 12) 4 13 Lc betac
    tauc Nmomc (by norm_num [betac]) (by norm_num [tauc]) ?_ ?_ ?_ ?_ ?_ ?_ α
  · refine rowZ_bound (gg0 12) (gg1 12) (gg2 12) 4 3 betac tauc
      (by norm_num [betac]) (by norm_num [gg0]) (by norm_num [gg1]) (by norm_num [gg2]) ?_
    norm_num [gg0, gg1, gg2, l1, betac, tauc]
  · decide
  · refine wsum_bound (gg0 12) (gg1 12) (gg2 12) 4 Lc betac
      (by norm_num [Lc]) ?_
    norm_num [gg0, gg1, gg2, l1, Lc, betac]
  · decide
  · exact wsum_length_le Lc _ 0
      (qrow_entry_length_le (gg0 12) (gg1 12) (gg2 12) 3
        (by norm_num [gg0]) (by norm_num [gg1]) (by norm_num [gg2]) 4)
  · rfl

private theorem integral_lo (α : ℝ) (hα : 0 ≤ α) :
    (∫ t in (0 : ℝ)..1, t ^ 3 * Q 12 α t ^ 4)
      = horner α Nmomc / ((Lc : ℝ) * (2 * M 12 * (3 + α)) ^ 4) :=
  integral_moment_packed 12 4 (by norm_num) α hα Lc (by norm_num [Lc]) Nmomc
    (by
      intro j hj
      interval_cases j <;> norm_num [Lc])
    (pev_Nmomc α)

set_option maxHeartbeats 2000000 in
-- the degree-10 Bernstein identity exceeds the default budget
/-- The degree-ten polynomial is strictly positive on `0 ≤ α ≤ 6`. After multiplication
by `6 ^ 10`, it is a positive linear combination of `α ^ j * (6 - α) ^ (10 - j)`. -/
private lemma P_pos {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 6) :
    0 < 67214552328 + 108758874312 * α + 64248083658 * α ^ 2 + 8893434528 * α ^ 3 - 26471207052 * α ^ 4 + 9402730740 * α ^ 5 - 77587159 * α ^ 6 - 46242248 * α ^ 7 - 3634800 * α ^ 8 - 118976 * α ^ 9 - 1456 * α ^ 10 := by
  have hu : (0 : ℝ) ≤ 6 - α := by linarith
  have h0 : (0:ℝ) ≤ 67214552328 * (6 - α) ^ 10 :=
    mul_nonneg (by norm_num) (pow_nonneg hu 10)
  have h1 : (0:ℝ) ≤ 1324698769152 * α ^ 1 * (6 - α) ^ 9 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hα 1)) (pow_nonneg hu 9)
  have h2 : (0:ℝ) ≤ 11210565079296 * α ^ 2 * (6 - α) ^ 8 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hα 2)) (pow_nonneg hu 8)
  have h3 : (0:ℝ) ≤ 51982093082304 * α ^ 3 * (6 - α) ^ 7 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hα 3)) (pow_nonneg hu 7)
  have h4 : (0:ℝ) ≤ 112831785636336 * α ^ 4 * (6 - α) ^ 6 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hα 4)) (pow_nonneg hu 6)
  have h5 : (0:ℝ) ≤ 136300060037952 * α ^ 5 * (6 - α) ^ 5 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hα 5)) (pow_nonneg hu 5)
  have h6 : (0:ℝ) ≤ 172834300408608 * α ^ 6 * (6 - α) ^ 4 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hα 6)) (pow_nonneg hu 4)
  have h7 : (0:ℝ) ≤ 277236880276032 * α ^ 7 * (6 - α) ^ 3 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hα 7)) (pow_nonneg hu 3)
  have h8 : (0:ℝ) ≤ 281516219316936 * α ^ 8 * (6 - α) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hα 8)) (pow_nonneg hu 2)
  have h9 : (0:ℝ) ≤ 131510134768320 * α ^ 9 * (6 - α) ^ 1 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hα 9)) (pow_nonneg hu 1)
  have h10 : (0:ℝ) ≤ 19805743188000 * α ^ 10 :=
    mul_nonneg (by norm_num) (pow_nonneg hα 10)
  have hid : (6 : ℝ) ^ 10 * (67214552328 + 108758874312 * α + 64248083658 * α ^ 2 + 8893434528 * α ^ 3 - 26471207052 * α ^ 4 + 9402730740 * α ^ 5 - 77587159 * α ^ 6 - 46242248 * α ^ 7 - 3634800 * α ^ 8 - 118976 * α ^ 9 - 1456 * α ^ 10) = 67214552328 * (6 - α) ^ 10 + 1324698769152 * α ^ 1 * (6 - α) ^ 9 + 11210565079296 * α ^ 2 * (6 - α) ^ 8 + 51982093082304 * α ^ 3 * (6 - α) ^ 7 + 112831785636336 * α ^ 4 * (6 - α) ^ 6 + 136300060037952 * α ^ 5 * (6 - α) ^ 5 + 172834300408608 * α ^ 6 * (6 - α) ^ 4 + 277236880276032 * α ^ 7 * (6 - α) ^ 3 + 281516219316936 * α ^ 8 * (6 - α) ^ 2 + 131510134768320 * α ^ 9 * (6 - α) ^ 1 + 19805743188000 * α ^ 10 := by
    ring
  rcases le_total α (6 / (2 * 1)) with h | h
  · have hpos : (0 : ℝ) < 67214552328 * (6 - α) ^ 10 :=
      mul_pos (by norm_num) (pow_pos (by linarith) 10)
    linarith
  · have hpos : (0 : ℝ) < 19805743188000 * α ^ 10 :=
      mul_pos (by norm_num) (pow_pos (by linarith) 10)
    linarith

set_option maxHeartbeats 2000000 in
-- clearing denominators across the batch identity exceeds the default budget
/-- For `12 ≤ n ≤ 13` and `0 ≤ α ≤ 17`, feasibility `c n α ^ 2 ≤ A n α` implies
that the classical Sendov numerical bound `R n α` is strictly less than one. -/
public theorem finite_range {n : ℕ} (h0 : 12 ≤ n) (h1 : n ≤ 13) {α : ℝ}
    (hα : 0 ≤ α) (_hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) : R n α < 1 := by
  have h3 : (0 : ℝ) < 3 + α := three_add_pos hα
  have hMn := alpha_le_half_M (n := n) (by omega) hfeas
  -- feasibility caps α at M n / 2, which for a low batch is sharper than the ambient α ≤ 17
  have hUn : α ≤ 6 := by
    have hcast : ((n : ℕ) : ℝ) ≤ (13 : ℝ) := by exact_mod_cast h1
    have hMle : M n ≤ (13 : ℝ) - 1 := by simp only [M]; linarith
    linarith [_hα']
  have hb := R_le_batch (n₀ := 12) (n := n) (n₁ := 13) (by norm_num) h0 h1 hα
    (c_lo_nonneg hα hUn) hfeas
  rw [show ((12 : ℕ) : ℝ) - 4 = 8 by norm_num] at hb
  rw [show (8 : ℝ) / 2 = ((4 : ℕ) : ℝ) by norm_num] at hb
  simp only [Real.rpow_natCast] at hb
  rw [integral_lo α hα, M_lo, M_hi, A_hi] at hb
  push_cast at hb
  have hid : (1 : ℝ) / 6 + 1 / (4 * (3 + α)) + 1 / (2 * 11) + 1 / (4 * 11 * (3 + α))
      + (1 - 2 * α / 12) ^ 2 * 13 * 12 * (13 - 2) / (4 * (3 + α))
        * (horner α Nmomc / ((Lc : ℝ) * (2 * 11 * (3 + α)) ^ 4))
      = 1 - (67214552328 + 108758874312 * α + 64248083658 * α ^ 2 + 8893434528 * α ^ 3 - 26471207052 * α ^ 4 + 9402730740 * α ^ 5 - 77587159 * α ^ 6 - 46242248 * α ^ 7 - 3634800 * α ^ 8 - 118976 * α ^ 9 - 1456 * α ^ 10) / (442743840 * (3 + α) ^ 5) := by
    simp only [Lc, Nmomc, horner_cons, horner_nil]
    push_cast
    field_simp
    ring
  rw [hid] at hb
  have hP := P_pos hα hUn
  have hq : 0 < (67214552328 + 108758874312 * α + 64248083658 * α ^ 2 + 8893434528 * α ^ 3 - 26471207052 * α ^ 4 + 9402730740 * α ^ 5 - 77587159 * α ^ 6 - 46242248 * α ^ 7 - 3634800 * α ^ 8 - 118976 * α ^ 9 - 1456 * α ^ 10) / (442743840 * (3 + α) ^ 5) := div_pos hP (by positivity)
  linarith

end B12_13

end Sendov.Classical

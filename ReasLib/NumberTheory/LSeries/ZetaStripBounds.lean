/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/
module

public import ReasLib.Analysis.Complex.Topology
public import Mathlib.Analysis.SpecificLimits.Normed
public import ReasLib.NumberTheory.LSeries.ZetaEulerProduct
public import ReasLib.NumberTheory.LSeries.ZetaAbelContinuation
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Bounds for the Riemann zeta function

The estimate from Abel summation is uniform away from `0` and the
pole. On each half-plane `0 < σ ≤ re s` this gives a linear bound in the height.
-/

@[expose] public section

open scoped BigOperators Topology
open Real Set Filter Topology MeasureTheory Complex

/-- The centered Abel formula at cutoff one has constant term one half. -/
theorem riemannZeta.norm_sub_principal_le {s : ℂ} (hs : 0 < s.re) (hne : s ≠ 1) :
    ‖riemannZeta s - (s - 1)⁻¹‖ ≤ 1 / 2 + ‖s‖ * (1 / 2 * (1 / s.re)) := by
  let J := ∫ t in Ioi (1 : ℝ), (((Int.fract t : ℝ) : ℂ) - 1 / 2) *
    (t : ℂ) ^ (-(s + 1))
  have he := riemannZeta.sum_cpow_neg_eq_centered zero_lt_one hs hne
  have ht : ‖J‖ ≤ 1 / 2 * (1 / s.re) := by
    simpa only [J, Real.one_rpow] using riemannZeta.norm_centered_integral_le zero_lt_one hs
  have hz : riemannZeta s = (1 / 2 + (s - 1)⁻¹) - s * J := by
    simp at he
    rw [show 1 - s = -(s - 1) by ring, inv_neg] at he
    unfold J
    simp
    linear_combination -he
  rw [hz, sub_right_comm, add_sub_cancel_right]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · simp
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

theorem norm_riemannZeta_le {s : ℂ} (hs : 0 < s.re) (hne : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 1 / 2 + ‖(s - 1)⁻¹‖ + ‖s‖ * (1 / 2 * (1 / s.re)) := by
  linarith [riemannZeta.norm_sub_principal_le hs hne,
    norm_sub_norm_le (riemannZeta s) ((s - 1)⁻¹)]

/-- In the open real strip, ζ(x) is negative. More precisely its real
part is at most x / (x - 1). -/
theorem riemannZeta.re_le_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (riemannZeta x).re ≤ x / (x - 1) := by
  have hp := hx.1
  have hn := sub_ne_zero.mpr hx.2.ne
  have h := (re_le_norm _).trans
    (riemannZeta.norm_sub_principal_le (s := x) hp (by exact_mod_cast hx.2.ne))
  rw [sub_re, ← ofReal_one, ← ofReal_sub, ← ofReal_inv, ofReal_re,
    norm_real, Real.norm_eq_abs, abs_of_pos hp, ofReal_re] at h
  rw [show x / (x - 1) = 1 + (x - 1)⁻¹ by field_simp; ring]
  have he : x * (1 / 2 * (1 / x)) = 1 / 2 := by field_simp
  linarith

theorem riemannZeta.im_ne_zero_of_mem_Ioo {s : ℂ} (hs : s.re ∈ Ioo (0 : ℝ) 1)
    (hz : riemannZeta s = 0) : s.im ≠ 0 := by
  intro hi
  have hn := (re_le_of_mem_Ioo hs).trans_lt (div_neg_of_pos_of_neg hs.1 (sub_neg.mpr hs.2))
  rw [show (s.re : ℂ) = s by apply Complex.ext <;> simp [hi], hz, zero_re] at hn
  exact lt_irrefl _ hn

/-- The pole and centered remainder are both controlled on the right
half of the critical strip outside the unit ball about the pole. -/
theorem norm_riemannZeta_le_of_half_le_re {z : ℂ}
    (hre : 1 / 2 ≤ z.re) (hz : 1 ≤ ‖z - 1‖) :
    ‖riemannZeta z‖ ≤ 3 / 2 + ‖z‖ := by
  have hne : z ≠ 1 := by rintro rfl; norm_num at hz
  have h := norm_riemannZeta_le (by linarith : 0 < z.re) hne
  rw [norm_inv] at h
  have hr : 1 / z.re ≤ 2 := (div_le_iff₀ (by linarith : 0 < z.re)).mpr (by linarith)
  linarith [inv_le_one_of_one_le₀ hz, mul_le_mul_of_nonneg_left hr (norm_nonneg z)]

/-- A linear height bound on any right half-plane strictly inside the
domain of the Abel formula. -/
theorem riemannZeta.norm_le_of_one_le_abs_im {z : ℂ}
    (hre : 0 < z.re) (him : 1 ≤ |z.im|) :
    ‖riemannZeta z‖ ≤ 2 + |z.im| / (2 * z.re) := by
  have hz : 1 ≤ ‖z - 1‖ := him.trans (by simpa using Complex.abs_im_le_norm (z - 1))
  have h := norm_riemannZeta_le hre (by rintro rfl; norm_num at him)
  rw [norm_inv] at h
  have hn := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos hre] at hn
  refine h.trans ?_
  calc
    _ ≤ 1 / 2 + 1 + (z.re + |z.im|) * (1 / 2 * (1 / z.re)) :=
      add_le_add (add_le_add le_rfl (inv_le_one_of_one_le₀ hz))
        (mul_le_mul_of_nonneg_right hn (by positivity))
    _ = 2 + |z.im| / (2 * z.re) := by field_simp; ring

/-- The same bound on a disc, in terms of its left edge and its centre. -/
theorem riemannZeta.norm_le_on_disc {c z : ℂ} {r : ℝ} (hr : r < c.re)
    (ht : 1 + r ≤ |c.im|) (hz : ‖z - c‖ ≤ r) :
    ‖riemannZeta z‖ ≤ 2 + (|c.im| + r) / (2 * (c.re - r)) := by
  have hx := (re_mem_Icc_of_norm_sub_le hz).1
  obtain ⟨hy, hy'⟩ := abs_im_mem_Icc_of_norm_sub_le hz
  refine (norm_le_of_one_le_abs_im ((sub_pos.mpr hr).trans_le hx) (by linarith)).trans ?_
  have hr₀ := (norm_nonneg _).trans hz
  have ha := sub_pos.mpr hr
  gcongr

/-- A disc missing the real axis misses the pole of zeta. -/
theorem analyticOnNhd_riemannZeta_closedBall_of_lt_abs_im {c : ℂ} {r : ℝ}
    (h : r < |c.im|) : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall c r) := by
  refine analyticOn_riemannZeta.mono ?_
  rintro z hz (rfl : z = 1)
  apply h.not_ge
  rw [Metric.mem_closedBall, Complex.dist_eq] at hz
  simpa using (Complex.abs_im_le_norm (1 - c)).trans hz

/-- The centers of the unit discs used for the logarithmic derivative are zero-free. -/
theorem riemannZeta_ne_zero_three_halves (t : ℝ) :
    riemannZeta (3 / 2 + Complex.I * t) ≠ 0 := by
  apply riemannZeta_ne_zero_of_one_lt_re
  rw [Complex.add_re, Complex.I_mul_re]
  norm_num

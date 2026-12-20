/-
Copyright (c) 2026 LeanCert Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanCert Contributors
Project repository: https://github.com/optpku/ReasLib
-/
import ReasLib.NumberTheory.Harmonic.EulerMascheroniBounds
import ReasLib.NumberTheory.LogarithmicIntegral.Series
import ReasLib.NumberTheory.LogarithmicIntegral.PrincipalValue
import ReasLib.Analysis.SpecialFunctions.Logarithm
import Architect
import LeanCert.Tactic.IntervalAuto

/-!
# The logarithmic integral at two

Euler–Maclaurin correction and the positive exponential-integral series
control the full integral. Cancellation between the symmetric logarithms
then controls both tails, for arbitrary real cutoffs.
-/

open Real Set

/-- A uniform estimate for the symmetric integrand on the entire open interval.
The poles in the two separate logarithms cancel in the rational bounds. -/
@[blueprint "symm_inv_log"
  (title := "Symmetrization of inverse log")
  (statement := /-- For $0<t<1$ the symmetric integrand lies in $(1,3/2)$. -/)
  (discussion := 767)]
theorem Li2.g_mem_Ioo {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    Li2.g t ∈ Ioo 1 (3 / 2) := by
  rw [Li2.g_eq]
  refine ⟨one_lt_symmetric_inv_log ht ht', ?_⟩
  have hm := log_neg (sub_pos.mpr ht') (show 1 - t < 1 by linarith)
  have hp := lt_log_one_add_of_pos ht
  have ht2 : 0 < 2 * t / (t + 2) := by positivity
  have hf : 1 - (1 - t)⁻¹ ≤ log (1 - t) := one_sub_inv_le_log_of_pos (by linarith)
  calc
    _ < 1 / (2 * t / (t + 2)) + 1 / (1 - (1 - t)⁻¹) := by
      apply add_lt_add_of_lt_of_le (one_div_lt_one_div_of_lt ht2 hp)
      rw [one_div, one_div, inv_le_inv_of_neg hm (hf.trans_lt hm)]
      exact hf
    _ = _ := by
      rw [show 1 - (1 - t)⁻¹ = -t / (1 - t) by field_simp; ring]
      field_simp
      ring

/-- When 1 − t ≤ exp (−u), the positive reciprocal exceeds 1 / log 2
and the negative reciprocal is bounded below by −1 / u. -/
theorem Li2.g_gt_near_one {t u : ℝ} (hu : 0 < u) (ht : 1 - t ≤ exp (-u)) (ht' : t < 1) :
    1 / log 2 - 1 / u < Li2.g t := by
  have ht₀ : 0 < t := by linarith [exp_lt_one_iff.mpr (neg_neg_of_pos hu)]
  have hp : 0 < log (1+t) := log_pos (by linarith)
  have hm := (log_le_iff_le_exp (sub_pos.mpr ht')).mpr ht
  rw [Li2.g_eq, sub_eq_add_neg, ← div_neg]
  apply add_lt_add_of_lt_of_le
  · exact one_div_lt_one_div_of_lt hp (log_lt_log (by linarith) (by linarith))
  · rw [one_div, one_div, inv_le_inv_of_neg (neg_lt_zero.mpr hu)
      (hm.trans_lt (neg_lt_zero.mpr hu))]
    exact hm

/-- Any subinterval of [0,1] admits the same two integral estimates.
Values at the singular endpoints do not enter the bounds. -/
theorem Li2.integral_g_mem_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ t in a..b, Li2.g t) ∈ Icc (b - a) ((b - a) * (3 / 2)) := by
  have h : IntervalIntegrable Li2.g MeasureTheory.volume a b :=
    Li2.g_intervalIntegrable_full.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc ha hb)
  have hmem (t : ℝ) (ht : t ∈ Ioo a b) :=
    Li2.g_mem_Ioo (ha.trans_lt ht.1) (ht.2.trans_le hb)
  constructor
  · simpa using intervalIntegral.integral_mono_on_of_le_Ioo hab
      (intervalIntegrable_const (c := (1 : ℝ))) h fun t ht ↦ (hmem t ht).1.le
  · simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on_of_le_Ioo hab h
        (intervalIntegrable_const (c := (3 / 2 : ℝ))) fun t ht ↦ (hmem t ht).2.le

/-- Eight terms suffice for the enclosure of the analytic part of li(2). -/
theorem Real.integral_exp_sub_one_div_bounds_log_two :
    (∫ t in (0 : ℝ)..log 2, (exp t - 1) / t) ∈ Icc (0.834461 : ℝ) 0.834462 := by
  let S (x : ℝ) := ∑ n ∈ Finset.range 8, x ^ (n + 1) / ((↑(n + 1) : ℝ) * ↑(n + 1).factorial)
  have hmono : MonotoneOn S (Ici 0) := by
    intro x hx y _ h
    change 0 ≤ x at hx
    unfold S
    gcongr
  have hx := log_nonneg (le_of_lt (show (1 : ℝ) < 2 by norm_num))
  have h := integral_exp_sub_one_div_remainder hx 8
  rw [exp_log zero_lt_two] at h
  have hlo : (0.834461 : ℝ) ≤ S (log 2) := by
    refine le_trans ?_ (hmono (show (0.6931471803 : ℝ) ∈ Set.Ici 0 by norm_num) hx log_two_gt_d9.le)
    norm_num [S, Finset.sum_range_succ, Nat.factorial]
  have hhi : S (log 2) ≤ (0.8344611 : ℝ) := by
    refine le_trans (hmono hx (show (0.6931471808 : ℝ) ∈ Set.Ici 0 by norm_num) log_two_lt_d9.le) ?_
    norm_num [S, Finset.sum_range_succ, Nat.factorial]
  have herr : log 2 ^ (8 + 1) / ((↑(8 + 1 : ℕ) : ℝ) * ↑(8 + 1).factorial) * 2 ≤ 0.0000001 := by
    grw [log_two_lt_d9]
    norm_num [Nat.factorial]
  constructor
  · exact hlo.trans (sub_nonneg.mp h.1)
  · exact (sub_le_iff_le_add.mp (h.2.trans herr)).trans (by linarith)

attribute [blueprint "li2-eq"] li.two_eq_symmetric
attribute [blueprint "li_minus_Li"] li.sub_Li
attribute [blueprint "li2-bounds-weak"] Li2.integral_g_mem_Icc

/-- A simultaneous enclosure of the iterated logarithm in the series at two. -/
theorem Real.log_log_two_mem_Icc : log (log 2) ∈ Set.Icc (-0.366513) (-0.366512) := by
  constructor <;> interval_auto (trust := kernel)

namespace li

@[blueprint "Ramanujan-Soldner-constant"
  (title := "The logarithmic integral at two")
  (statement := /-- $1.0451 \leq \mathrm{li}(2) \leq 1.0452$. -/)
  (proof := /-- Use the series up to degree eight and the Euler--Maclaurin bounds. -/)
  (discussion := 759)]
theorem two_approx : li 2 ∈ Set.Icc 1.0451 1.0452 := by
  rw [eq_eulerMascheroni_add_log_log_add_integral one_lt_two]
  obtain ⟨hll_lo, hll_hi⟩ := log_log_two_mem_Icc
  obtain ⟨hs_lo, hs_hi⟩ := integral_exp_sub_one_div_bounds_log_two
  obtain ⟨hγ_lo, hγ_hi⟩ := eulerMascheroniConstant_mem_Icc
  constructor <;> linarith

end li

/-- A numerical estimate for any trimmed central interval, including the full
integral when a = 0 and b = 1. Only the total width of the two tails matters. -/
@[blueprint "li2-bounds"
  (title := "Bounds for the symmetric integral and its truncations")
  (statement := /-- Removing tails of combined length $d$ subtracts between
    $d$ and $3d/2$ from the symmetric integral at two. -/)
  (discussion := 759)]
theorem Li2.integral_g_trimmed {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ t in a..b, Li2.g t) ∈ Icc (1.0451 - (a + 1 - b) * (3 / 2))
      (1.0452 - (a + 1 - b)) := by
  have h (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
      IntervalIntegrable Li2.g MeasureTheory.volume x y :=
    Li2.g_intervalIntegrable_full.mono_set (by
      rw [uIcc_of_le hxy, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc hx hy)
  have ha' := hab.trans hb
  have hb' := ha.trans hab
  have e : (∫ t in (0:ℝ)..a, Li2.g t) + (∫ t in a..b, Li2.g t) +
      (∫ t in b..(1:ℝ), Li2.g t) = li 2 := by
    rw [intervalIntegral.integral_add_adjacent_intervals (h _ _ le_rfl ha ha') (h _ _ ha hab hb),
      intervalIntegral.integral_add_adjacent_intervals (h _ _ le_rfl hb' hb) (h _ _ hb' hb le_rfl)]
    exact li.two_eq_symmetric.symm
  obtain ⟨h₁, h₂⟩ := Li2.integral_g_mem_Icc le_rfl ha ha'
  obtain ⟨h₃, h₄⟩ := Li2.integral_g_mem_Icc hb' hb le_rfl
  obtain ⟨hl, hu⟩ := li.two_approx
  constructor <;> linarith

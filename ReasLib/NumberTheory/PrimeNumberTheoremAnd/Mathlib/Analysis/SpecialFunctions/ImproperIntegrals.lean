/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import ReasLib.NumberTheory.PrimeNumberTheoremAnd.Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Improper-integral estimates

Elementary power-integral evaluations and convergence criteria for interval integrals on
half-lines.
-/

@[expose] public section

open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology

theorem integral_interval_rpow_neg_one_sub {ε m n : ℝ} (hε : 0 < ε) (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∫ u in m..n, u ^ (-1 - ε) = (m ^ (-ε) - n ^ (-ε)) / ε := by
  have h0notIcc : (0 : ℝ) ∉ Set.Icc m n := by
    intro hx
    exact (not_le.mpr (lt_of_lt_of_le zero_lt_one hm)) hx.1
  have h0not : (0 : ℝ) ∉ Set.uIcc m n := by simpa [uIcc_of_le hmn] using h0notIcc
  have hrne : (-1 - ε) ≠ (-1 : ℝ) := by
    intro h
    exact (ne_of_gt hε) (by linarith [h])
  have hint : ∫ u in m..n, u ^ (-1 - ε)
      = (n ^ ((-1 - ε) + 1) - m ^ ((-1 - ε) + 1)) / ((-1 - ε) + 1) := by
    simpa using integral_rpow (a := m) (b := n) (r := -1 - ε) (Or.inr ⟨hrne, h0not⟩)
  calc
    ∫ u in m..n, u ^ (-1 - ε)
        = (n ^ ((-1 - ε) + 1) - m ^ ((-1 - ε) + 1)) / ((-1 - ε) + 1) := hint
    _ = (n ^ (-ε) - m ^ (-ε)) / (-ε) := by
      simp [sub_eq_add_neg, add_left_comm, add_comm]
    _ = (m ^ (-ε) - n ^ (-ε)) / ε := by ring

theorem integral_interval_rpow_neg_le {ε m n : ℝ} (hε : 0 < ε) (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∫ u in m..n, u ^ (-1 - ε) ≤ (1 / ε) * m ^ (-ε) := by
  rw [integral_interval_rpow_neg_one_sub hε hm hmn, div_eq_mul_one_div, mul_comm]
  gcongr
  exact sub_le_self _ (Real.rpow_nonneg (le_trans zero_le_one (le_trans hm hmn)) _)

theorem intervalIntegral.tendsto_integral_Ioi_of_ae_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (g : ℝ → ℝ) (c : ℝ)
    (hfm : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Ioi c)))
    (hbound : ∀ᵐ u ∂MeasureTheory.volume.restrict (Ioi c), ‖f u‖ ≤ g u)
    (hg : MeasureTheory.IntegrableOn g (Ioi c) MeasureTheory.volume) :
    Tendsto (fun N : ℕ => ∫ u in c..N, f u) atTop (𝓝 (∫ u in Ioi c, f u)) :=
  intervalIntegral_tendsto_integral_Ioi c (MeasureTheory.IntegrableOn.mono' hg hfm hbound)
    tendsto_natCast_atTop_atTop

/-- `∫_{1}^∞ u^{-re s - 1} = 1 / re s` for `0 < re s`. -/
theorem integral_Ioi_rpow_neg_re_sub_one {s : ℂ} (hs : 0 < s.re) :
    ∫ u in Ioi (1 : ℝ), u ^ (-s.re - 1) = 1 / s.re := by
  have ha : (-s.re - 1) < -1 := by linarith
  have hc : 0 < (1 : ℝ) := zero_lt_one
  have h := integral_Ioi_rpow_of_lt (a := (-s.re - 1)) ha (c := (1 : ℝ)) hc
  have h' : ∫ u in Ioi (1 : ℝ), u ^ (-s.re - 1) = - (1 : ℝ) ^ (-s.re) / (-s.re) := by
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h
  calc
    ∫ u in Ioi (1 : ℝ), u ^ (-s.re - 1)
        = - (1 : ℝ) ^ (-s.re) / (-s.re) := h'
    _ = - (1 : ℝ) / (-s.re) := by simp [Real.one_rpow]
    _ = 1 / s.re := by simp

open Complex in
/-- The reciprocal squared norm on a vertical line is integrable away from the imaginary axis. -/
theorem poisson_kernel_integrable (x : ℝ) (hx : x ≠ 0) :
    Integrable (fun t : ℝ ↦ (‖x + t * I‖ ^ 2)⁻¹) := by
  simp_rw [← normSq_eq_norm_sq, normSq_add_mul_I]
  apply (integrable_comp_mul_left_iff _ hx).mp
  have hscale : (fun t : ℝ ↦ (x ^ 2 + (x * t) ^ 2)⁻¹) =
      fun t ↦ (1 / x ^ 2) * (1 + t ^ 2)⁻¹ := by
    ext t
    field_simp
  rw [hscale]
  exact integrable_inv_one_add_sq.const_mul _

open Complex in
/-- The integral of the reciprocal squared norm on the upper tail is at most `1 / T`. -/
theorem integral_evaluation' (x T : ℝ) (hT : 0 < T) :
    ∫ (t : ℝ) in Ici T, (‖x + t * I‖ ^ 2)⁻¹ ≤ T⁻¹ := by
  have h_integrable : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Ioi T) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hT
  rw [integral_Ici_eq_integral_Ioi]
  calc
    _ ≤ ∫ (t : ℝ) in Ioi T, t ^ (-2 : ℝ) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity) h_integrable
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := hT.trans ht
      rw [← normSq_eq_norm_sq, normSq_add_mul_I, rpow_neg ht_pos.le, rpow_two]
      exact (inv_le_inv₀ (by positivity) (by positivity)).2 (le_add_of_nonneg_left (sq_nonneg x))
    _ = T⁻¹ := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) hT]
      norm_num [rpow_neg_one]

open Complex in
/-- The integral of the reciprocal squared norm on the lower tail is at most `1 / T`. -/
theorem integral_evaluation (x T : ℝ) (hT : 0 < T) :
    ∫ (t : ℝ) in Iic (-T), (‖x + t * I‖ ^ 2)⁻¹ ≤ T⁻¹ := by
  have h := integral_evaluation' x T hT
  rw [integral_Ici_eq_integral_Ioi] at h
  rw [← integral_comp_neg_Ioi]
  simpa only [← normSq_eq_norm_sq, normSq_add_mul_I, even_two.neg_pow] using h

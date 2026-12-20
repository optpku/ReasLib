/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robby Sneiderman
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/
module

public import ReasLib.Analysis.Complex.VerticalStrip
public import ReasLib.Analysis.SpecialFunctions.Gamma.EulerLimit
public import ReasLib.Analysis.Meromorphic.Conjugation
public import ReasLib.Analysis.PSeries.Shift
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Digamma from Euler's product

Locally uniform convergence of Euler's approximants gives convergence of
their logarithmic derivatives. Subtracting the limit at 1 gives an
absolutely convergent series on the complement of the poles.
-/

public section
noncomputable section

open Filter Topology Finset ComplexConjugate

namespace Complex

theorem analyticAt_Gamma {z : ℂ} (h : Gamma z ≠ 0) : AnalyticAt ℂ Gamma z := by
  simpa only [inv_inv] using (show AnalyticAt ℂ (Gamma⁻¹)⁻¹ z from
    (differentiable_one_div_Gamma.analyticAt z).inv (inv_ne_zero h))

theorem analyticAt_digamma {z : ℂ} (h : Gamma z ≠ 0) : AnalyticAt ℂ digamma z :=
  (analyticAt_Gamma h).deriv.div (analyticAt_Gamma h) h

@[simp] theorem digamma_conj (z : ℂ) : digamma (conj z) = conj (digamma z) :=
  logDeriv_conj_of_commute Gamma_conj z

private theorem ne_zero_add_nat {z : ℂ} (hz : 0 < z.re) (k : ℕ) : z + k ≠ 0 := by
  have hp : 0 < (z + k).re := by simp; positivity
  exact fun e ↦ by simp [e] at hp

private theorem gammaSeq_props {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : n ≠ 0) :
    DifferentiableAt ℂ (fun s ↦ GammaSeq s n) z ∧
      logDeriv (fun s ↦ GammaSeq s n) z =
        log n - ∑ j ∈ range (n + 1), (z + j)⁻¹ := by
  have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hg : (n : ℂ) ^ z ≠ 0 := cpow_ne_zero_iff.mpr (.inl h0)
  have hp : (∏ j ∈ range (n+1), (z+j)) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ ↦ ne_zero_add_nat hz i)
  have hd : DifferentiableAt ℂ (fun s : ℂ ↦ (n : ℂ) ^ s) z := by fun_prop (disch := simp [h0])
  unfold GammaSeq
  constructor
  · exact (hd.mul_const _).div (by fun_prop) hp
  rw [logDeriv_fun_div (f := fun s ↦ (n : ℂ) ^ (s : ℂ) * n.factorial)
      (g := fun s ↦ ∏ j ∈ range (n + 1), (s + j)) z (mul_ne_zero hg hf) hp (hd.mul_const _) (by fun_prop),
    logDeriv_fun_mul (f := fun s : ℂ ↦ (n : ℂ) ^ s) (g := fun _ ↦ (n.factorial : ℂ)) z hg hf hd (by fun_prop),
    logDeriv_fun_prod (f := fun j : ℕ ↦ fun s : ℂ ↦ s + j)
      (fun j _ ↦ ne_zero_add_nat hz j) (by intros; fun_prop)]
  simp [logDeriv_apply, deriv_const_cpow_id, hg]

private def partialPsi (z : ℂ) (n : ℕ) :=
  log n - ∑ j ∈ range (n + 1), (z + j)⁻¹

private theorem tendsto_log_sub_sum_inv {z : ℂ} (hz : ∀ n : ℕ, z ≠ -n) :
    Tendsto (partialPsi z) atTop (𝓝 (digamma z)) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (-z.re)
  induction k generalizing z with
  | zero =>
    have hp : 0 < z.re := by simp at hk; linarith
    have hd : ∀ᶠ n : ℕ in atTop,
        DifferentiableOn ℂ (fun w ↦ GammaSeq w n) {w : ℂ | 0 < w.re} := by
      filter_upwards [eventually_gt_atTop 0] with n hn w hw
      exact (gammaSeq_props hw hn.ne').1.differentiableWithinAt
    refine (logDeriv_tendsto (isOpen_lt continuous_const continuous_re) hp
      tendstoLocallyUniformlyOn_GammaSeq hd (Gamma_ne_zero_of_re_pos hp)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn using (gammaSeq_props hp hn.ne').2
  | succ k ih =>
    have hz' : ∀ n : ℕ, z + 1 ≠ -n := fun n e ↦ hz (n+1) (by push_cast; linear_combination e)
    have h := ih hz' (by push_cast at hk; simp; linarith)
    rw [digamma_apply_add_one z hz] at h
    have hi : Tendsto (fun n : ℕ ↦ (z + 1 + n)⁻¹) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_inv]
      apply Tendsto.inv_tendsto_atTop
      refine tendsto_atTop_mono (fun n ↦ re_le_norm (z + 1 + (n : ℂ))) ?_
      simp only [add_re, natCast_re]
      exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    have h' := (h.add hi).sub_const z⁻¹
    rw [add_zero, add_sub_cancel_right] at h'
    refine h'.congr fun n ↦ ?_
    unfold partialPsi
    rw [sum_range_succ, sum_range_succ' (fun j : ℕ ↦ (z + j)⁻¹)]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, add_assoc, add_comm (1 : ℂ)]
    abel

private theorem norm_inv_sub_inv_le {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ}
    (hw' : a * (n + 1 : ℝ) ≤ ‖w‖) (hz' : b * (n + 1 : ℝ) ≤ ‖z‖) :
    ‖w⁻¹ - z⁻¹‖ ≤ (‖z - w‖ / (a * b)) * (1 / (n + 1 : ℝ)^2) := by
  rw [show w⁻¹ - z⁻¹ = (z - w) / (w * z) by field_simp,
      norm_div, norm_mul, mul_one_div, div_div,
      show a * b * (n + 1 : ℝ)^2 = (a * (n + 1 : ℝ)) * (b * (n + 1 : ℝ)) by ring]
  gcongr

private theorem eventually_ge_half (z : ℂ) :
    ∀ᶠ n : ℕ in atTop, (1/2 : ℝ) * (n + 1) ≤ ‖z + n‖ := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 - 2*z.re))]
    with n hn
  refine le_trans ?_ (re_le_norm _)
  simp only [add_re, natCast_re]
  linarith

/-- The difference series. Both parameters may be anywhere off the poles. -/
theorem hasSum_digamma_sub {z w : ℂ} (hz : ∀ n : ℕ, z ≠ -n) (hw : ∀ n : ℕ, w ≠ -n) :
    HasSum (fun n : ℕ ↦ (w + n)⁻¹ - (z + n)⁻¹) (digamma z - digamma w) := by
  have hs : Summable (fun n : ℕ ↦ (w + n)⁻¹ - (z + n)⁻¹) := by
    apply Summable.of_norm_bounded_eventually_nat
      ((Real.summable_one_div_nat_add_one_pow (p := 2) (by decide)).mul_left (‖z-w‖ / (1/2 * (1/2))))
    filter_upwards [eventually_ge_half w, eventually_ge_half z] with n hw' hz'
    simpa only [add_sub_add_right_eq_sub] using norm_inv_sub_inv_le
      (by simpa using sub_ne_zero.mpr (hw n)) (by simpa using sub_ne_zero.mpr (hz n))
      (by norm_num) (by norm_num) hw' hz'
  have h := (tendsto_log_sub_sum_inv hz).sub (tendsto_log_sub_sum_inv hw)
  have ht := hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine (tendsto_nhds_unique ht (h.congr fun n ↦ ?_)) ▸ hs.hasSum
  simp [Function.comp, partialPsi, sum_sub_distrib]

theorem hasSum_digamma {z : ℂ} (hz : ∀ n : ℕ, z ≠ -n) :
    HasSum (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹ - (z + n)⁻¹)
      (digamma z + Real.eulerMascheroniConstant) := by
  simpa [digamma_one, add_comm (1 : ℂ)] using hasSum_digamma_sub hz (w := 1)
    (fun n h ↦ ne_zero_add_nat (z := 1) (by simp) n (by rw [h, neg_add_cancel]))

private theorem log_step {w : ℂ} (hw : 0 ≤ w.re) (hs : 2 ≤ ‖w‖) :
    ‖log (w + 1) - log w - w⁻¹‖ ≤ 1 / ‖w‖ ^ 2 := by
  have h0 : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hr : 0 < (1 + w⁻¹).re := by
    rw [add_re, one_re, inv_re]
    exact add_pos_of_pos_of_nonneg one_pos (div_nonneg hw (normSq_nonneg _))
  have ha := abs_le.mp (abs_arg_le_pi_div_two_iff.mpr hw)
  have hb := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hr))
  have hlog := (log_mul_eq_add_log_iff h0 (by simpa using ne_zero_add_nat hr 0)).mpr
    (by constructor <;> linarith)
  rw [mul_add, mul_one, mul_inv_cancel₀ h0] at hlog
  have hi : ‖w⁻¹‖ ≤ 1/2 := by rw [norm_inv, ← one_div]; gcongr
  rw [hlog, add_sub_cancel_left]
  refine (norm_log_one_add_sub_self_le (hi.trans_lt (by norm_num))).trans ?_
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), one_div, ← inv_pow, ← norm_inv]
  gcongr
  rw [← one_div, div_le_iff₀ (by linarith : 0 < 1 - ‖w⁻¹‖)]
  linarith

private theorem tendsto_log_add_nat (z : ℂ) :
    Tendsto (fun n : ℕ ↦ log (z + ((n + 1 : ℕ) : ℂ)) - log n) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_inv, norm_natCast]
    exact Tendsto.inv_tendsto_atTop tendsto_natCast_atTop_atTop
  have ht := (hi.const_mul (z + 1)).const_add (1 : ℂ)
  rw [mul_zero, add_zero] at ht
  have he := (continuousAt_clog one_mem_slitPlane).tendsto.comp ht
  rw [log_one] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0,
    ht.eventually (eventually_ne_nhds one_ne_zero)] with n hn hn'
  have eq := log_ofReal_mul (Nat.cast_pos.mpr hn) hn'
  simp only [Function.comp_apply, natCast_log, ofReal_natCast] at eq ⊢
  rw [show z + ((n + 1 : ℕ) : ℂ) = (n : ℂ) * (1 + (z+1) * (n : ℂ)⁻¹)
    by have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
       push_cast
       field_simp
       ring, eq, add_sub_cancel_left]

/-- Uniform first-order approximation on the closed right half-plane. -/
theorem norm_digamma_sub_log_le {z : ℂ} (hz : 0 ≤ z.re) (h : 2 ≤ ‖z‖) :
    ‖digamma z - log z‖ ≤ 3 / ‖z‖ := by
  have hp : 0 < ‖z‖ := by linarith
  have hsq (j : ℕ) : ‖z + j‖ ^ 2 = ‖z‖ ^ 2 + 2 * z.re * j + (j : ℝ)^2 := by
    simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, natCast_re, natCast_im]
    ring
  have h2 (j : ℕ) : 2 ≤ ‖z + j‖ := by
    have : 0 ≤ 2 * z.re * j := by positivity
    nlinarith [sq_nonneg (j : ℝ), hsq j, norm_nonneg (z + j)]
  have hn : ∀ j : ℕ, z ≠ -j := fun j e ↦ by have hh := h2 j; norm_num [e] at hh
  have ht := ((tendsto_log_add_nat z).add (tendsto_log_sub_sum_inv hn)).sub_const (log z)
  rw [zero_add] at ht
  apply le_of_tendsto ht.norm
  refine Eventually.of_forall fun n ↦ ?_
  let L := fun j : ℕ ↦ log (z + j)
  have eq : log (z + ((n + 1 : ℕ) : ℂ)) - log n + partialPsi z n - log z =
      ∑ j ∈ range (n+1), (L (j + 1) - L j - (z + j)⁻¹) := by
    rw [sum_sub_distrib, sum_range_sub]
    simp [partialPsi, L]
    ring
  rw [eq]
  refine (norm_sum_le _ _).trans <|
    le_trans (b := ∑ j ∈ range (n+1), 2 * (1 / (‖z‖ + (j : ℝ)) ^ 2)) ?_ ?_
  · apply sum_le_sum
    intro j _
    simp only [L, Nat.cast_add, Nat.cast_one, ← add_assoc]
    refine (log_step (by simp; positivity) (h2 j)).trans ?_
    have : 0 ≤ 2 * z.re * j := by positivity
    have hp' : 0 < ‖z + j‖ := lt_of_lt_of_le (by norm_num) (h2 j)
    field_simp
    nlinarith [hsq j, sq_nonneg (‖z‖ - j)]
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Real.sum_shifted_inv_sq_le hp _) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  field_simp
  linarith

/-- Logarithmic growth on the whole half-plane, with leading coefficient one. -/
theorem exists_norm_digamma_le_log {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, a ≤ z.re → ‖digamma z‖ ≤ Real.log (‖z‖ + 2) + C := by
  have hK := (isCompact_closedBall (0 : ℂ) 2).inter_right
    (isClosed_le (continuous_const (y := a)) continuous_re)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := digamma) fun z hz ↦
    (analyticAt_digamma (Gamma_ne_zero_of_re_pos (ha.trans_le hz.2))).continuousAt.continuousWithinAt
  refine ⟨max B (2 + Real.pi), le_trans (by positivity) (le_max_right _ _), fun z hz ↦ ?_⟩
  rcases le_total ‖z‖ 2 with hs | hs
  · have hk := hB z ⟨by simpa [Metric.mem_closedBall] using hs, hz⟩
    exact (hk.trans (le_max_left _ _)).trans (le_add_of_nonneg_left
      (Real.log_nonneg (by linarith [norm_nonneg z])))
  have hd := norm_digamma_sub_log_le (ha.le.trans hz) hs
  have hlog := norm_le_abs_re_add_abs_im (log z)
  rw [log_re, log_im, abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ ‖z‖))] at hlog
  have hb : 3 / ‖z‖ ≤ 2 := (div_le_iff₀ (by linarith : 0 < ‖z‖)).mpr (by linarith)
  linarith [abs_arg_le_pi z, le_max_right B (2 + Real.pi), norm_sub_norm_le (digamma z) (log z),
    Real.log_le_log (by linarith : 0 < ‖z‖) (by linarith : ‖z‖ ≤ ‖z‖ + 2)]

open Asymptotics Set

/-- Subpolynomial growth along a family of arguments in a right strip.
In particular this covers scaled and reflected vertical lines. -/
theorem isBigO_digamma_comp {ι : Type*} {L : Filter ι} {f : ι → ℂ} {t : ι → ℝ}
    {a b r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hf : ∀ᶠ i in L, (f i).re ∈ Icc a b ∧ ‖(f i).im‖ ≤ ‖t i‖) :
    (fun i ↦ digamma (f i)) =O[L] fun i ↦ (1 + ‖t i‖) ^ r := by
  obtain ⟨C, hC, hc⟩ := exists_norm_digamma_le_log ha
  refine IsBigO.of_bound ((|b|+2)^r / r + C) ?_
  filter_upwards [hf] with i hi
  have hnorm : ‖f i‖ + 2 ≤ (|b|+2) * (1+‖t i‖) := by
    have h := norm_le_abs_re_add_abs_im (f i)
    rw [abs_of_pos (ha.trans_le hi.1.1), ← Real.norm_eq_abs (f i).im] at h
    nlinarith [hi.1.2, hi.2, le_abs_self b, norm_nonneg (t i), abs_nonneg b]
  rw [Real.norm_of_nonneg (by positivity), add_mul, div_mul_eq_mul_div, ← Real.mul_rpow
    (by positivity : 0 ≤ |b|+2) (by positivity : 0 ≤ 1 + ‖t i‖)]
  refine (hc _ hi.1.1).trans (add_le_add ?_ ?_)
  · exact (Real.log_le_log (by positivity) hnorm).trans
      (Real.log_le_rpow_div (by positivity) hr)
  · exact le_mul_of_one_le_right hC (Real.one_le_rpow (by simp) hr.le)

theorem isBigO_digamma_div_two_add_one {a b r : ℝ} (ha : -2 < a) (hr : 0 < r) :
    (fun s : ℂ ↦ digamma (s/2+1)) =O[atImInfty (Icc a b)] fun s ↦ (1 + ‖s.im‖)^r := by
  refine isBigO_digamma_comp (a := a/2+1) (b := b/2+1) (t := im) (by linarith) hr ?_
  filter_upwards [eventually_re_mem (Icc a b)] with s hs
  simp only [add_re, div_ofNat_re, one_re, add_im, div_ofNat_im, one_im, add_zero,
    Set.mem_Icc, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by linarith [abs_nonneg s.im]⟩

end Complex

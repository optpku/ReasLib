/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.Complex.Disc.Interpolation
import ReasLib.NumberTheory.LSeries.LogDerivRegion
import ReasLib.NumberTheory.LSeries.ZetaLogDerivative
import ReasLib.NumberTheory.LSeries.ZetaLogDirichletSeries

/-!
# Logarithmic growth to the right of the critical line

In the moving-disc estimate every residue term vanishes under the critical
line hypothesis. Interpolating with the Euler product then gives a
sublogarithmic bound on every fixed smaller disc.
-/

open Complex Set riemannZeta

namespace RiemannHypothesis

local notation "ζ" => riemannZeta

/-- For radii less than one the whole closed disc is strictly to the
right of the critical line. No height restriction is necessary. -/
theorem zeroesNear_eq_empty (h : RiemannHypothesis) (t : ℝ) {r : ℝ} (hr : r < 1) :
    zeroesNear t r = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨hz, hdist⟩ := mem_zeroesNear.mp ha
  apply riemannHypothesis_iff_nonvanishing.mp h a _ hz
  have hb := (re_mem_Icc_of_norm_sub_le hdist).1
  simp at hb
  linarith

/-- Interpolation between the fixed bound from absolute convergence and
the moving-disc estimate saves a positive power of the logarithm. -/
theorem exists_logDeriv_rpow_bound (h : RiemannHypothesis) {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ p ∈ Ioo (0 : ℝ) 1, ∃ D : ℝ, 0 < D ∧ ∀ z : ℂ, 2 ≤ |z.im| → σ ≤ z.re →
      ‖logDeriv ζ z‖ ≤ D * Real.log |z.im| ^ p := by
  let u := max (1 / 2) (3 / 2 - σ)
  have hu : u < 1 := max_lt (by norm_num) (by linarith)
  have hu' : 1 / 4 < u := lt_of_lt_of_le (by norm_num) (le_max_left ..)
  obtain ⟨R, huR, hR⟩ := exists_between hu
  obtain ⟨r, hRr, hr⟩ := exists_between hR
  have h₀ : 0 < (1 : ℝ) / 4 := by norm_num
  let p := (Real.log u - Real.log (1 / 4)) / (Real.log R - Real.log (1 / 4))
  have hp : p ∈ Ioo (0 : ℝ) 1 := log_radius_ratio_mem_Ioo h₀ hu' huR
  obtain ⟨C, hC, hd⟩ := exists_disc_bounds (h₀.trans (hu'.trans huR)).le hRr hr
  let M := ‖logDeriv ζ ((5/4 : ℝ) : ℂ)‖ + 1
  have hM : 0 < M := by unfold M; positivity
  have heuler (x : ℂ) (hx : 5/4 ≤ x.re) : ‖logDeriv ζ x‖ ≤ M :=
    (norm_logDeriv_le_of_le_re (by norm_num) hx).trans (le_add_of_nonneg_right zero_le_one)
  let D := max (M / Real.log 2 ^ p) (M ^ (1 - p) * C ^ p)
  have h₂ := Real.log_pos one_lt_two
  refine ⟨p, hp, D, by unfold D; positivity, fun z ht hz ↦ ?_⟩
  have hL := Real.log_le_log zero_lt_two ht
  have hL₀ := h₂.trans_le hL
  rcases le_total (3/2) z.re with hs | hs
  · refine (heuler z (by linarith)).trans ?_
    have h₂p := Real.rpow_pos_of_pos h₂ p
    calc
      M = M / Real.log 2 ^ p * Real.log 2 ^ p := (div_mul_cancel₀ _ h₂p.ne').symm
      _ ≤ _ := mul_le_mul (le_max_left ..) (Real.rpow_le_rpow h₂.le hL hp.1.le)
        h₂p.le (by positivity)
  let c : ℂ := 3/2 + I * z.im
  have hdist : ‖z - c‖ ≤ u := by
    rw [show z - c = ((z.re - 3/2 : ℝ) : ℂ) by apply Complex.ext <;> simp [c],
      norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hs)]
    exact le_trans (by linarith : -(z.re - 3/2) ≤ 3/2 - σ) (le_max_right ..)
  have hn (x : ℂ) (hx : ‖x - c‖ ≤ R) : ζ x ≠ 0 := by
    intro he
    have hmem := (mem_zeroesNear (t := z.im)).mpr ⟨he, hx.trans hRr.le⟩
    simp [h.zeroesNear_eq_empty z.im hr] at hmem
  have hf : DifferentiableOn ℂ (logDeriv ζ) (Metric.closedBall c R) := by
    intro x hx
    rw [mem_closedBall_iff_norm] at hx
    have ha := analyticOnNhd_riemannZeta_closedBall_of_lt_abs_im
      (show R < |c.im| by simp [c]; linarith) x (mem_closedBall_iff_norm.mpr hx)
    exact (ha.deriv.div ha (hn x hx)).differentiableAt.differentiableWithinAt
  have hi (x : ℂ) (hx : ‖x - c‖ ≤ 1 / 4) : ‖logDeriv ζ x‖ ≤ M := by
    apply heuler
    have hle := (re_mem_Icc_of_norm_sub_le hx).1
    simp [c] at hle
    linarith
  have ho (x : ℂ) (hx : ‖x - c‖ ≤ R) : ‖logDeriv ζ x‖ ≤ C * Real.log |z.im| := by
    have he := (hd z.im ht).2 x hx (hn x hx)
    rwa [h.zeroesNear_eq_empty z.im hr, Finset.sum_empty, sub_zero] at he
  have he := norm_le_interp_of_mem_closedBall h₀ hu' huR
    (hf.mono Metric.ball_subset_closedBall) hf.continuousOn hi ho hdist
  dsimp only at he
  rw [Real.mul_rpow hC.le hL₀.le, ← mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

/-- Every fixed strip strictly to the right of the critical line has a
sublogarithmic growth exponent. -/
theorem logDerivRegion (h : RiemannHypothesis) {A : ℝ} (hA : A ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ p ∈ Ioo (0 : ℝ) 1, LogDerivRegion A 0 p := by
  have hs : 1 / 2 < 1 - A := by linarith [hA.2]
  have hn (z : ℂ) (hz : 1 - A ≤ z.re) :=
    riemannHypothesis_iff_nonvanishing.mp h z (hs.trans_le hz)
  obtain ⟨p, hp, C, hC, hb⟩ := h.exists_logDeriv_rpow_bound hs
  refine ⟨p, hp, ⟨hA.1, hA.2.le⟩, le_rfl, hp.1.le, fun z _ ↦ hn z, C, hC, ?_⟩
  intro z ht hz
  rw [Real.rpow_zero, div_one] at hz
  exact ⟨hn z hz, hb z (by linarith) hz⟩

end RiemannHypothesis

/-- The critical line implies the classical zero-free condition with
every parameter at least two, including the boundary of the region. -/
theorem RiemannHypothesis.classicalZeroFree (h : RiemannHypothesis)
    {R : ℝ} (hR : 2 ≤ R) : riemannZeta.classicalZeroFree R := by
  intro σ t ht hσ
  have hlt : 2 < R * Real.log t :=
    hR.trans_lt (lt_mul_of_one_lt_right (by linarith) (Real.one_lt_log_of_three_le ht))
  have hdiv := one_div_lt_one_div_of_lt (by norm_num) hlt
  apply riemannHypothesis_iff_nonvanishing.mp h
  simpa using (show 1 / 2 < σ by linarith)

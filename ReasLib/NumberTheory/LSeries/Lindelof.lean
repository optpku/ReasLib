/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.Complex.CauchyEstimate
import ReasLib.Analysis.Asymptotics.PowerLog
import ReasLib.NumberTheory.LSeries.CriticalLine
import ReasLib.NumberTheory.LSeries.ZetaGrowth

/-!
# Lindelöf bounds and the reciprocal criterion

Three-circles interpolation saves a power of the logarithm in the bound
for the logarithmic derivative. The interval Grönwall inequality converts
this saving into arbitrarily small powers of height, in both directions.
For the converse, a bound on the reciprocal must persist down to bounded
heights. We use a punctured neighbourhood to detect a zero.
-/

open Complex Set Filter riemannZeta
open scoped Topology

local notation "ζ" => riemannZeta

namespace RiemannHypothesis

/-- At positive distance to the right of the critical line both ζ and its
reciprocal have subpower growth, uniformly in the real part. -/
theorem exists_max_norm_inv_le_rpow (h : RiemannHypothesis) {σ ε : ℝ}
    (hσ : 1 / 2 < σ) (hε : 0 < ε) :
    ∃ T : ℝ, 3 ≤ T ∧ ∀ z : ℂ, T ≤ |z.im| → σ ≤ z.re →
      max ‖ζ z‖ ‖(ζ z)⁻¹‖ ≤ |z.im| ^ ε := by
  obtain ⟨p, hp, D, hD, hb⟩ := h.exists_logDeriv_rpow_bound hσ
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (Real.eventually_exp_mul_log_rpow_le_rpow hp.2 hε (1 + 2 * D))
  refine ⟨max 3 T, le_max_left .., fun z ht hz ↦ ?_⟩
  obtain ⟨ht₃, ht'⟩ := max_le_iff.mp ht
  have hi : z.im ≠ 0 := by rintro he; norm_num [he] at ht₃
  let L := Real.log |z.im| ^ p
  have hL : 1 ≤ L := Real.one_le_rpow (Real.one_lt_log_of_three_le ht₃).le hp.1.le
  have hK := mul_pos hD (zero_lt_one.trans_le hL)
  refine (max_norm_inv_le_of_logDeriv_le hi hK (d := 1 / 2) (by norm_num) (by linarith)
    (fun w hw hr ↦ ⟨riemannHypothesis_iff_nonvanishing.mp h w (by linarith), ?_⟩)).trans ?_
  · simpa only [hw] using hb w (by rw [hw]; linarith) (hz.trans hr)
  refine le_trans ?_ (hT _ ht')
  calc
    _ ≤ Real.exp (D * L) * Real.exp (1 + D * L * (1 / 2)) :=
      mul_le_mul_of_nonneg_right (by rw [add_comm]; exact Real.add_one_le_exp _)
        (Real.exp_pos _).le
    _ ≤ Real.exp ((1 + 2 * D) * L) := by rw [← Real.exp_add, Real.exp_le_exp]; linarith

/-- A uniform bound at all heights, including the assigned value at the pole. -/
theorem exists_norm_inv_bound (h : RiemannHypothesis) {σ ε : ℝ}
    (hσ : 1 / 2 < σ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, σ ≤ z.re → ‖(ζ z)⁻¹‖ ≤ C * (1 + |z.im|) ^ ε := by
  obtain ⟨T, _, hb⟩ := h.exists_max_norm_inv_le_rpow hσ hε
  let K := Icc σ 2 ×ℂ Icc (-T) T
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M, hM⟩ := exists_norm_inv_bound_on_compact hK fun z hz ↦
    riemannHypothesis_iff_nonvanishing.mp h z (hσ.trans_le (mem_reProdIm.mp hz).1.1)
  let C := max 2 M
  have hC : 2 ≤ C := le_max_left ..
  refine ⟨C, by linarith, fun z hz ↦ ?_⟩
  have h₁ := le_add_of_nonneg_right (a := (1 : ℝ)) (abs_nonneg z.im)
  rcases le_total T |z.im| with ht | ht
  · refine (le_trans (le_max_right ..) (hb z ht hz)).trans ?_
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ C))
    exact Real.rpow_le_rpow (abs_nonneg _) (by linarith) hε.le
  refine le_trans ?_ (le_mul_of_one_le_right (by linarith : 0 ≤ C) (Real.one_le_rpow h₁ hε.le))
  rcases le_total 2 z.re with hr | hr
  · have he := max_norm_inv_le_of_one_lt_re one_lt_two hr
    norm_num at he
    simpa only [norm_inv] using he.2.trans hC
  exact (hM z (mem_reProdIm.mpr ⟨⟨hz, hr⟩, abs_le.mp ht⟩)).trans (le_max_right ..)

/-- The Lindelöf estimate holds in a slightly enlarged half-plane.
The width of the enlargement depends only on the requested exponent. -/
theorem lindelof_strip (h : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Ioo (0 : ℝ) (1 / 4), ∃ T : ℝ, 3 ≤ T ∧ ∀ z : ℂ,
      T ≤ |z.im| → 1 / 2 - δ ≤ z.re → ‖ζ z‖ ≤ |z.im| ^ ε := by
  let q := ε / 4
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨δ, hδ, hδ', hR, hp⟩ := exists_radius_log_ratio_lt
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 : ℝ) / 2 < 3 / 4 by norm_num) hq
  let p := (Real.log (1 / 2 + δ) - Real.log (1 / 2 - δ)) /
    (Real.log (3 / 4) - Real.log (1 / 2 - δ))
  have h₀ : 0 < 1 / 2 - δ := by linarith
  have hr : 1 / 2 - δ < 1 / 2 + δ := by linarith
  have hpp : p ∈ Ioo (0 : ℝ) 1 := log_radius_ratio_mem_Ioo h₀ hr hR
  obtain ⟨T, hT, hb⟩ := h.exists_max_norm_inv_le_rpow
    (show (1 : ℝ) / 2 < 1 / 2 + δ by linarith) hq
  refine ⟨δ, ⟨hδ, by linarith⟩, T + 1, by linarith, fun z ht hz ↦ ?_⟩
  have ht' : 4 ≤ |z.im| := by linarith
  have ht₁ : 1 ≤ |z.im| := by linarith
  have ht₂ : 1 ≤ |z.im| ^ 2 := one_le_pow₀ ht₁
  rcases le_total (1 / 2 + δ) z.re with hx | hx
  · exact ((le_max_left ..).trans (hb z (by linarith) hx)).trans
      (Real.rpow_le_rpow_of_exponent_le ht₁ (by unfold q; linarith))
  let c := 1 + I * z.im
  have hc : c.re = 1 := by simp [c]
  have hi : c.im = z.im := by simp [c]
  have hz' : ‖z - c‖ ≤ 1 / 2 + δ := by
    rw [show z - c = ((z.re - 1 : ℝ) : ℂ) by apply Complex.ext <;> simp [c],
      norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hd := (analyticOnNhd_riemannZeta_closedBall_of_lt_abs_im
    (show 3 / 4 < |c.im| by rw [hi]; linarith)).differentiableOn
  have ha (x : ℂ) (hdx : ‖x - c‖ ≤ 1 / 2 - δ) : ‖ζ x‖ ≤ (|z.im| ^ 2) ^ q := by
    have hxr := (re_mem_Icc_of_norm_sub_le hdx).1
    obtain ⟨hx₁, hx₂⟩ := abs_im_mem_Icc_of_norm_sub_le hdx
    rw [hi] at hx₁ hx₂
    refine ((le_max_left ..).trans (hb x (by linarith) (by linarith))).trans ?_
    exact Real.rpow_le_rpow (abs_nonneg _) (by nlinarith) hq.le
  have ho (x : ℂ) (hdx : ‖x - c‖ ≤ 3 / 4) : ‖ζ x‖ ≤ |z.im| ^ 2 := by
    refine (norm_le_on_disc (by linarith) (by rw [hi]; linarith) hdx).trans ?_
    rw [hc, hi]
    norm_num
    rw [← sq_abs z.im, div_div_eq_mul_div, div_one]
    nlinarith
  have he := norm_le_interp_of_mem_closedBall h₀ hr hR
    (hd.mono Metric.ball_subset_closedBall) hd.continuousOn ha ho hz'
  calc
    _ ≤ ((|z.im| ^ 2) ^ q) ^ (1 - p) * (|z.im| ^ 2) ^ p := he
    _ ≤ (|z.im| ^ 2) ^ q * (|z.im| ^ 2) ^ q := by
      refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le ht₂ hp.le)
        (by positivity) (by positivity)
      exact Real.rpow_le_self_of_one_le (Real.one_le_rpow ht₂ hq.le)
        (by linarith [hpp.1])
    _ = _ := by
      rw [← Real.rpow_add (zero_lt_one.trans_le ht₂), ← Real.rpow_natCast_mul (abs_nonneg _)]
      congr 1
      unfold q
      norm_num
      ring

/-- Moving the left edge of the half-plane a distance b past the
critical line costs at most b in the Lindelöf exponent. -/
theorem lindelof_halfPlane (h : RiemannHypothesis) {b q : ℝ} (hb : 0 ≤ b) (hq : 0 < q) :
    ∃ C > (0 : ℝ), ∃ T ≥ (3 : ℝ), ∀ s : ℂ, T ≤ |s.im| → 1/2 - b ≤ s.re →
      ‖ζ s‖ ≤ C * |s.im| ^ (b + q) := by
  obtain ⟨δ, hδ, U, hU, hu⟩ := h.lindelof_strip hq
  obtain ⟨K, hK, V, hV, hv⟩ := exists_lhs_norm_bound (1/2 - b)
  refine ⟨max K 1, by positivity, max U V, hU.trans (le_max_left ..), fun s ht hs ↦ ?_⟩
  obtain ⟨hu', hv'⟩ := max_le_iff.mp ht
  have hx := hV.trans hv'
  rcases le_total (1/2) s.re with hr | hr
  · refine (hu s hu' (by linarith [hδ.1])).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le hx (le_add_of_nonneg_left hb)).trans
      (le_mul_of_one_le_left (by positivity) (le_max_right ..))
  have hz := hu (1 - s) (by simpa using hu') (by rw [sub_re, one_re]; linarith [hδ.1])
  rw [sub_im, one_im, zero_sub, abs_neg] at hz
  rw [add_comm b, Real.rpow_add (zero_lt_one.trans_le hx)]
  exact (hv s hv' ⟨hs, hr⟩).trans (mul_le_mul (le_max_left ..)
    (mul_le_mul hz (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
      (by positivity) (by positivity)) (by positivity) (by positivity))

open Asymptotics Metric in
/-- Every fixed derivative is little-o of height to any power strictly
above both zero and 1/2 − σ on the half-plane Re z ≥ σ. -/
theorem isLittleO_iteratedDeriv_rpow (h : RiemannHypothesis) (n : ℕ) {σ ε : ℝ}
    (hε : 0 < ε) (hσ : 1/2 - σ < ε) {ι : Type*} {l : Filter ι} {z : ι → ℂ}
    (ht : Tendsto (fun i ↦ |(z i).im|) l atTop) (hz : ∀ᶠ i in l, σ ≤ (z i).re) :
    (fun i ↦ iteratedDeriv n ζ (z i)) =o[l] fun i ↦ |(z i).im| ^ ε := by
  obtain ⟨b, hl, hr⟩ := exists_between (max_lt hε hσ)
  obtain ⟨hb, hx⟩ := max_lt_iff.mp hl
  obtain ⟨q, hq, hq'⟩ := exists_between (sub_pos.mpr hr)
  let δ := min 1 (b - (1/2 - σ))
  have hδ : 0 < δ := lt_min one_pos (sub_pos.mpr hx)
  have ha : δ ≤ 1 := min_le_left ..
  have hb' : δ ≤ b - (1/2 - σ) := min_le_right ..
  obtain ⟨C, hC, T, hT, hbnd⟩ := h.lindelof_halfPlane hb.le hq
  have ho := ((Real.isLittleO_rpow_of_lt (show b + q < ε by linarith)).const_mul_left
    (C * (2 : ℝ) ^ (b + q))).comp_tendsto ht
  refine ho.iteratedDeriv_of_sphere (g := fun _ ↦ ζ) (z := z) n hδ ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (T + 1)), hz] with i hi hzi
  have hd := analyticOnNhd_riemannZeta_closedBall_of_lt_abs_im
    (show δ < |(z i).im| by linarith)
  refine ⟨hd.differentiableOn.diffContOnCl_ball (Set.Subset.refl _), fun w hw ↦ ?_⟩
  have hdist := mem_closedBall_iff_norm.mp (sphere_subset_closedBall hw)
  obtain ⟨hy₁, hy₂⟩ := abs_im_mem_Icc_of_norm_sub_le hdist
  have hr := (re_mem_Icc_of_norm_sub_le hdist).1
  refine (hbnd w (by linarith) (by linarith)).trans ?_
  simp only [Function.comp_apply]
  rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (by linarith)
    (by positivity)) hC.le

end RiemannHypothesis

/-- The reciprocal criterion for RH. The value of field inversion at zero
does not detect zeros directly. Approaching along the punctured neighbourhood
makes the norm of the reciprocal tend to infinity. -/
theorem riemannHypothesis_iff_norm_inv_bound :
    RiemannHypothesis ↔ ∀ σ : ℝ, 1 / 2 < σ → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, σ ≤ z.re → ‖(ζ z)⁻¹‖ ≤ C * (1 + |z.im|) ^ ε := by
  refine ⟨fun h _ hσ _ hε ↦ h.exists_norm_inv_bound hσ hε, fun h ↦ ?_⟩
  apply riemannHypothesis_iff_nonvanishing.mpr
  intro s hs he
  obtain ⟨σ, hσ, hσ'⟩ := exists_between hs
  obtain ⟨C, hC, hb⟩ := h σ hσ 1 zero_lt_one
  have ht : Tendsto ζ (𝓝[≠] s) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, eventually_ne_zero s⟩
    simpa only [he] using
      (differentiableAt_riemannZeta (ne_one_of_zero he)).continuousAt.continuousWithinAt
        (s := {s}ᶜ) |>.tendsto
  have hr := (continuous_re.continuousAt.eventually (lt_mem_nhds hσ')).filter_mono
    (nhdsWithin_le_nhds (s := {s}ᶜ))
  have hi := (continuous_im.abs.continuousAt.eventually
    (gt_mem_nhds (lt_add_one |s.im|))).filter_mono (nhdsWithin_le_nhds (s := {s}ᶜ))
  have hu := (tendsto_norm_inv_nhdsNE_zero_atTop.comp ht).eventually
    (eventually_gt_atTop (C * (1 + (|s.im| + 1))))
  obtain ⟨z, hz, hi', hu'⟩ := (hr.and (hi.and hu)).exists
  have hv := hb z hz.le
  rw [Real.rpow_one] at hv
  exact hu'.not_ge (hv.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right hi'.le _) hC.le))

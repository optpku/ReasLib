/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.Complex.RectangularContour.Decay
import ReasLib.Analysis.LaplaceTransform.Strip
import ReasLib.Analysis.LaplaceTransform.Series
import ReasLib.Analysis.Meromorphic.LogDeriv

/-!
# Moving Laplace pairings across a pole

Smoothness of the test function offsets polynomial growth of the
multiplier. A shift of truncated integrals needs only positive net decay.
-/

noncomputable section

open Complex Asymptotics Filter Set MeasureTheory Topology

namespace LaplaceTransform

variable {φ : ℝ → ℂ} {l u a b r : ℝ} {F G : ℂ → ℂ} {k : ℕ}

theorem pairing_eq_vertical (F : ℂ → ℂ) (φ : ℝ → ℂ) (a : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    pairing F φ a T = VIntegral' (fun s ↦ F s * bilateral φ (-s)) a (-T) T :=
  (VIntegral'_eq_integral_Ioo (fun s ↦ F s * bilateral φ (-s)) a (neg_le_self hT)).symm

theorem tendsto_pairing
    (hi : Integrable (fun t : ℝ ↦ F (a + t * I) * bilateral φ (-(a + t * I)))) :
    Tendsto (pairing F φ a) atTop (𝓝 (VerticalIntegral' (fun s ↦ F s * bilateral φ (-s)) a)) := by
  refine (tendsto_VIntegral' (f := fun s ↦ F s * bilateral φ (-s)) (a := a) hi).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT using (pairing_eq_vertical _ _ _ hT).symm

theorem pairing_congr (h : ∀ s : ℂ, s.re = a → F s = G s) : pairing F φ a = pairing G φ a := by
  funext T
  unfold pairing
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp; rw [h _ (by simp)])

namespace SmoothStrip

theorem analyticAt_neg (h : SmoothStrip φ l u k) {s : ℂ} (hs : -s.re ∈ Ioo l u) :
    AnalyticAt ℂ (fun z ↦ bilateral φ (-z)) s :=
  (h.strip.analyticOnNhd h.smooth.continuous (-s) (by simpa using hs)).comp analyticAt_id.neg

theorem continuous_vertical_neg (h : SmoothStrip φ l u k) (ha : -a ∈ Ioo l u) :
    Continuous (fun t : ℝ ↦ bilateral φ (-(a + t * I))) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (h.analyticAt_neg (s := a + t * I) (by simpa using ha)).continuousAt.comp
      (f := fun t : ℝ ↦ (a : ℂ) + t * I) (by fun_prop)

theorem pairing_add (h : SmoothStrip φ l u k) (ha : -a ∈ Ioo l u)
    (hf : Continuous (fun t : ℝ ↦ F (a + t * I)))
    (hg : Continuous (fun t : ℝ ↦ G (a + t * I))) (T : ℝ) :
    pairing (fun s ↦ F s + G s) φ a T = pairing F φ a T + pairing G φ a T := by
  have hφ := h.continuous_vertical_neg ha
  simp only [pairing, add_mul]
  rw [← mul_add, integral_add]
  · exact (hf.mul hφ).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · exact (hg.mul hφ).integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem isBigO_mul_bilateral (h : SmoothStrip φ l u k)
    (ha : -a ∈ Ioo l u) (hb : -b ∈ Ioo l u)
    (hF : F =O[atImInfty (Icc a b)] fun s ↦ (1 + ‖s.im‖) ^ r) :
    (fun s ↦ F s * bilateral φ (-s)) =O[atImInfty (Icc a b)]
      fun s ↦ (1 + ‖s.im‖) ^ (r - k) := by
  obtain ⟨C, hC, hφ⟩ := h.exists_norm_le_div_pow hb ha
  have hφ' : (fun s ↦ bilateral φ (-s)) =O[atImInfty (Icc a b)]
      fun s ↦ ((1 + ‖s.im‖)^k)⁻¹ := by
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_re_mem (Icc a b)] with s hs
    have ht := hφ (-s) (by simpa using And.intro (neg_le_neg hs.2) (neg_le_neg hs.1))
    rw [norm_neg] at ht
    rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv]
    refine ht.trans ?_
    rw [add_comm ‖s‖]
    gcongr
    exact abs_im_le_norm s
  refine (hF.mul hφ').congr' .rfl (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [Real.rpow_sub_natCast (by positivity), div_eq_mul_inv]

theorem tendsto_pairing_sub_of_simple_pole (h : SmoothStrip φ l u k)
    (ha : -a ∈ Ioo l u) (hb : -b ∈ Ioo l u)
    {p : ℂ} (hp : p.re ∈ Ioo a b) (A : ℂ)
    (hg : ∀ s : ℂ, s.re ∈ Icc a b → AnalyticAt ℂ G s)
    (hG : G =O[atImInfty (Icc a b)] fun s ↦ (1 + ‖s.im‖) ^ r) (hr : 0 ≤ r) (hr' : r < k) :
    Tendsto (fun T ↦ pairing (fun s ↦ G s + A / (s - p)) φ b T -
        pairing (fun s ↦ G s + A / (s - p)) φ a T)
      atTop (𝓝 (A * bilateral φ (-p))) := by
  let f := fun s ↦ (G s + A / (s - p)) * bilateral φ (-s)
  have hw (s : ℂ) (hs : s.re ∈ Icc a b) : AnalyticAt ℂ (fun z ↦ bilateral φ (-z)) s :=
    h.analyticAt_neg ⟨hb.1.trans_le (neg_le_neg hs.2), (neg_le_neg hs.1).trans_lt ha.2⟩
  have hf : HolomorphicOn f (Icc a b ×ℂ univ \ {p}) := by
    intro s hs
    have hne : s - p ≠ 0 := sub_ne_zero.mpr hs.2
    exact (((hg s hs.1.1).add (analyticAt_const.div
      (analyticAt_id.sub analyticAt_const) hne)).mul (hw s hs.1.1)).differentiableAt.differentiableWithinAt
  have hpc := Ioo_subset_Icc_self hp
  have hd : DifferentiableAt ℂ (fun s ↦ (G s * (s - p) + A) * bilateral φ (-s)) p :=
    ((((hg p hpc).differentiableAt.mul (by fun_prop)).add_const _).mul (hw p hpc).differentiableAt)
  have hpol := hd.isBigO_sub_principal (f := f) (by
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    have hs' : s - p ≠ 0 := sub_ne_zero.mpr hs
    unfold f
    field_simp)
  simp only [sub_self, mul_zero, zero_add] at hpol
  have hF := hG.add ((isBigO_div_sub_atImInfty A p _).trans (isBigO_one_atImInfty _ hr))
  have hh := (h.isBigO_mul_bilateral ha hb hF).tendsto_hIntegral_of_rpow
    (hp.1.trans hp.2).le (sub_neg.mpr hr')
  refine (tendsto_VIntegral'_sub_of_simple_pole hp hf hpol hh).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [pairing_eq_vertical _ _ _ hT, pairing_eq_vertical _ _ _ hT]

end SmoothStrip

end LaplaceTransform

/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Tauberian.DirichletSeries
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fourier limits for Dirichlet series with a simple pole at one

The test function needs only compact support and integrability on both
sides of the Fourier transform. In particular it applies
both to triangular windows and to smooth test functions.
-/

public section

open Real MeasureTheory Filter Set FourierTransform LSeries
open Complex hiding log
open scoped Topology

variable {A x : ℝ} {ψ : ℝ → ℂ} {G : ℂ → ℂ} {f : ℕ → ℂ}

namespace LSeries

private theorem integrable_mul_test {g k : ℝ → ℂ} (hg : ContinuousOn g (tsupport ψ))
    (hψ : Integrable ψ) (hK : HasCompactSupport ψ) (hk : Continuous k) :
    Integrable (fun t ↦ g t * ψ t * k t) := by
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ) ?_).mp
  · exact (IntegrableOn.continuousOn_mul hg hψ.integrableOn hK).mul_continuousOn
      hk.continuousOn hK
  · exact fun t ht ↦ subset_tsupport ψ <| show ψ t ≠ 0 from fun h ↦ ht (by simp [h])

set_option backward.isDefEq.respectTransparency false in
/-- Fourier inversion with the contribution of the pole separated off. -/
theorem sub_pole (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → LSeriesSummable f σ') (hψ : Integrable ψ) (hK : HasCompactSupport ψ) (hx : 0 < x) (σ' : ℝ) (hσ' : 1 < σ') :
    ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
    A * (x ^ (1 - σ') : ℝ) * ∫ u in Ici (- log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
    ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I) := by
  have l8 : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
    continuous_const.cpow (continuous_ofReal.mul continuous_const) (by simp [hx])
  have l4 : Integrable fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) :=
    integrable_mul_test (hf _ hσ').continuous_vertical.continuousOn hψ hK l8
  have e2 (u : ℝ) : σ' + u * I - 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re (sub_eq_zero.mp h); simp at this; linarith
  have l5 : Integrable fun a ↦ A * ↑(x ^ (1 - σ')) *
      (↑(x ^ (σ' - 1)) * (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    refine Integrable.const_mul (Integrable.const_mul (integrable_mul_test ?_ hψ hK l8) _) _
    exact (continuous_const.div (by fun_prop) e2).continuousOn
  simp_rw [(hf _ hσ').tsum_mul_fourier hψ hx, Real.integral_exp_mul_fourier hψ hx hσ',
    ← integral_const_mul, ← integral_sub l4 l5]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  have e1 : 1 < ((σ' : ℂ) + (u : ℂ) * I).re := by simp [hσ']
  simp_rw [hG' e1, sub_mul, ← mul_assoc]
  simp only [one_div, sub_right_inj, mul_eq_mul_right_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq,
    mul_eq_zero, I_ne_zero, or_false]
  field_simp [e2]; norm_cast; simp [mul_assoc, ← rpow_add hx]

theorem norm_x_cpow_it (x t : ℝ) (hx : 0 < x) : ‖(x : ℂ) ^ (t * I)‖ = 1 := by
  rw [cpow_def_of_ne_zero <| ofReal_ne_zero.mpr hx.ne', ← ofReal_log hx.le]
  convert norm_exp_ofReal_mul_I (t * x.log) using 2
  push_cast; ring_nf

private theorem tendsto_remainder
    (hG : ContinuousOn G {s | 1 ≤ s.re ∧ s.im ∈ tsupport ψ}) (hψ : Integrable ψ) (hK : HasCompactSupport ψ) (hx : 0 < x) :
    Tendsto (fun σ' : ℝ ↦ ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I)) (𝓝[>] 1)
      (𝓝 (∫ t : ℝ, G (1 + t * I) * ψ t * x ^ (t * I))) := by
  by_cases hh : tsupport ψ = ∅
  · simp [tsupport_eq_empty_iff.mp hh]
  obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hh
  let S : Set ℂ := reProdIm (Icc 1 2) (tsupport ψ)
  have l1 : IsCompact S := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_Icc.reProdIm (isClosed_tsupport ψ), (Metric.isBounded_Icc 1 2).reProdIm hK.isBounded⟩
  have l2 : S ⊆ {s : ℂ | 1 ≤ s.re ∧ s.im ∈ tsupport ψ} :=
    fun z hz ↦ ⟨(mem_reProdIm.mp hz).1.1, (mem_reProdIm.mp hz).2⟩
  obtain ⟨z, -, hmax⟩ := l1.exists_isMaxOn ⟨1 + a₀ * I, by simp [S, mem_reProdIm, ha₀]⟩ (hG.mono l2).norm
  have hm (u : ℝ) (hu : 1 ≤ u) : AEStronglyMeasurable (fun t : ℝ ↦
      G (u + t * I) * ψ t * x ^ (t * I)) volume := by
    apply Integrable.aestronglyMeasurable
    refine integrable_mul_test (hG.comp (by fun_prop) ?_) hψ hK ?_
    · exact fun t ht ↦ by simp [hu, ht]
    · exact continuous_const.cpow (continuous_ofReal.mul continuous_const) (by simp [hx])
  refine tendsto_integral_filter_of_dominated_convergence (bound := fun a ↦ ‖G z‖ * ‖ψ a‖)
    (eventually_of_mem (Icc_mem_nhdsGT_of_mem (by norm_num : (1 : ℝ) ∈ Set.Ico 1 2)) fun u hu ↦
      hm u hu.1)
    (eventually_of_mem (Icc_mem_nhdsGT_of_mem (by norm_num : (1 : ℝ) ∈ Set.Ico 1 2)) fun u hu ↦
      .of_forall fun v ↦ ?_)
    (hψ.norm.const_mul ‖G z‖)
    (.of_forall fun t ↦ ?_)
  · by_cases h : v ∈ tsupport ψ
    · simp_rw [norm_mul, norm_x_cpow_it x v hx, mul_one]
      exact mul_le_mul_of_nonneg_right (isMaxOn_iff.mp hmax _ (by simp [S, mem_reProdIm, hu.1, hu.2, h])) (norm_nonneg _)
    · have : v ∉ Function.support ψ := fun a ↦ h (subset_tsupport ψ a)
      simp [Function.notMem_support.mp this]
  · by_cases ht : t ∈ tsupport ψ
    · exact ((hG (1 + t * I) (by simp [ht])).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
        ⟨((continuous_ofReal.tendsto _).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds,
         eventually_nhdsWithin_of_forall fun _ hx' ↦
          by simp [(Set.mem_Ioi.mp hx').le, ht]⟩).mul_const _ |>.mul_const _
    · simp [image_eq_zero_of_notMem_tsupport ht]


private theorem tendsto_pole (hf : Integrable (𝓕 ψ)) (hx : 0 < x) :
    Tendsto (fun σ : ℝ ↦ (x ^ (1 - σ) : ℝ) *
      ∫ u in Ici (-Real.log x), rexp (-u * (σ - 1)) * 𝓕 ψ (u / (2 * π)))
       (𝓝[>] 1) (𝓝 (∫ u in Ici (-Real.log x), 𝓕 ψ (u / (2 * π)))) := by
  simp_rw [← integral_const_mul, ← mul_assoc, ← ofReal_mul, Real.rpow_def_of_pos hx,
    ← Real.exp_add]
  have hfi := (hf.comp_div (show 2 * π ≠ 0 by positivity)).restrict
    (s := Ici (-Real.log x))
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun σ ↦ (by fun_prop : Continuous (fun u : ℝ ↦
      (rexp (x.log * (1 - σ) + -u * (σ - 1)) : ℂ))).aestronglyMeasurable.mul
      hfi.aestronglyMeasurable) ?_ hfi.norm (.of_forall fun u ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have hle : x.log * (1 - σ) + -t * (σ - 1) ≤ 0 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (mem_Ici.mp ht)) (sub_nonneg.mpr (mem_Ioi.mp hσ).le)]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr hle)
  · have h : Continuous (fun σ : ℝ ↦
        (rexp (x.log * (1 - σ) + -u * (σ - 1)) : ℂ)) := by fun_prop
    simpa using ((h.tendsto 1).mono_left nhdsWithin_le_nhds).mul_const (𝓕 ψ (u / (2 * π)))

theorem tendsto_tsum_mul_fourier_of_pole
    (hf : ∀ σ : ℝ, 1 < σ → LSeriesSummable f σ)
    (hG : ContinuousOn G {s | 1 ≤ s.re ∧ s.im ∈ tsupport ψ})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hψ : Integrable ψ) (hK : HasCompactSupport ψ) (hF : Integrable (𝓕 ψ)) (hx : 0 < x) :
    Tendsto (fun σ : ℝ ↦ ∑' n, term f σ n * 𝓕 ψ (1 / (2 * π) * log (n / x)))
      (𝓝[>] 1) (𝓝 ((∫ t : ℝ, G (1 + t * I) * ψ t * x ^ (t * I)) +
        A * ∫ u in Ici (-log x), 𝓕 ψ (u / (2 * π)))) := by
  refine ((tendsto_remainder hG hψ hK hx).add
    ((tendsto_pole hF hx).const_mul (A : ℂ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  rw [← sub_pole hG' hf hψ hK hx σ hσ, ← mul_assoc, sub_add_cancel]

/-- Absolute summability at the boundary permits termwise passage to that line.
The multiplier need not be a Fourier transform. -/
theorem tendsto_tsum_term_mul_of_summable {a w : ℕ → ℂ}
    (hw : Summable fun n ↦ a n / n * w n) :
    Tendsto (fun σ : ℝ ↦ ∑' n, term a σ n * w n) (𝓝[>] 1)
      (𝓝 (∑' n, a n / n * w n)) := by
  refine tendsto_tsum_of_dominated_convergence hw.norm (fun n ↦ ?_) ?_
  · apply Tendsto.mul_const
    by_cases h : n = 0 <;> simp only [term, h, ↓reduceIte, CharP.cast_eq_zero, div_zero,
      tendsto_const_nhds_iff]
    refine tendsto_const_nhds.div ?_ (by simp [h])
    simpa using ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).const_cpow
  · filter_upwards [self_mem_nhdsWithin] with σ hσ n
    rw [norm_mul, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (norm_term_le_of_re_le_re a (s := 1) (by simpa using (mem_Ioi.mp hσ).le) n).trans
    by_cases hn : n = 0 <;> simp [term, hn]

/-- The pole and the regular boundary values give the full weighted sum
whenever the test function provides absolute summability. -/
theorem hasSum_mul_fourier_of_summable
    (hf : ∀ σ : ℝ, 1 < σ → LSeriesSummable f σ)
    (hG : ContinuousOn G {s | 1 ≤ s.re ∧ s.im ∈ tsupport ψ})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hψ : Integrable ψ) (hK : HasCompactSupport ψ) (hF : Integrable (𝓕 ψ)) (hx : 0 < x)
    (hs : Summable fun n ↦ f n / n * 𝓕 ψ (1 / (2 * π) * log (n / x))) :
    HasSum (fun n ↦ f n / n * 𝓕 ψ (1 / (2 * π) * log (n / x)))
      ((∫ t : ℝ, G (1 + t * I) * ψ t * x ^ (t * I)) +
        A * ∫ u in Ici (-log x), 𝓕 ψ (u / (2 * π))) := by
  rw [← tendsto_nhds_unique (tendsto_tsum_term_mul_of_summable hs)
    (tendsto_tsum_mul_fourier_of_pole hf hG hG' hψ hK hF hx)]
  exact hs.hasSum

end LSeries

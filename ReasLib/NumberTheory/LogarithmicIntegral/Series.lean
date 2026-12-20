/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.NumberTheory.LogarithmicIntegral.Basic
import ReasLib.Analysis.SpecialFunctions.ExponentialIntegral

/-!
# Series expansion of the logarithmic integral

Under y = log x a symmetric cut at one becomes an asymmetric cut at zero.
The derivative of log at one identifies the ratio of these cutoffs.
-/

open Real Set MeasureTheory Filter Topology

/-- Exponential substitution for finite positive endpoints. -/
theorem Real.integral_one_div_log_eq_integral_exp_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in a..b, 1 / log t = ∫ u in log a..log b, exp u / u := by
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := log a) (b := log b) (g := fun t ↦ 1 / log t) continuous_exp.continuousOn
    (fun t _ ↦ hasDerivAt_exp t) (fun t _ ↦ (exp_pos t).le)
  simpa only [Function.comp_apply, log_exp, exp_log ha, exp_log hb, one_div, div_eq_inv_mul, mul_one]
    using h.symm

/-- The lower branch is the negative of an ordinary exponential tail. -/
theorem Real.integral_one_div_log_zero_eq_tail {x : ℝ} (hx : 0 < x) :
    ∫ t in (0 : ℝ)..x, 1 / log t = -(∫ u in Ioi (-log x), exp (-u) / u) := by
  have hm : (fun t ↦ exp (-t)) '' Ioi (-log x) = Ioo 0 x := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨exp_pos _, (lt_log_iff_exp_lt hx).mp (neg_lt.mp ht)⟩
    · rintro ⟨hz, hz'⟩
      exact ⟨-log z, neg_lt_neg (log_lt_log hz hz'), by simp [exp_log hz]⟩
  have hd (t : ℝ) (_ : t ∈ Ioi (-log x)) :
      HasDerivWithinAt (fun t ↦ exp (-t)) (-exp (-t)) (Ioi (-log x)) t := by
    simpa using (hasDerivAt_neg t).exp.hasDerivWithinAt (s := Ioi (-log x))
  have hi : InjOn (fun t ↦ exp (-t)) (Ioi (-log x)) :=
    fun _ _ _ _ he ↦ neg_injective (exp_injective he)
  rw [intervalIntegral.integral_of_le hx.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← hm,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi, ← integral_neg]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    simp [smul_eq_mul, abs_of_pos (exp_pos _), div_eq_mul_inv]

namespace li

private theorem tendsto_cutoff {f : ℝ → ℝ} (h : HasDerivAt f 1 0) (h₀ : f 0 = 0) :
    Tendsto f (𝓝[>] 0) (𝓝[>] 0) ∧ Tendsto (fun ε ↦ f ε / ε) (𝓝[>] 0) (𝓝 1) := by
  have ht : Tendsto (fun ε ↦ f ε / ε) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_add, h₀, sub_zero, smul_eq_mul, div_eq_inv_mul] using
      h.tendsto_slope_zero_right
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩, ht⟩
  · simpa only [h₀] using h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin, ht.eventually (lt_mem_nhds zero_lt_one)] with ε hε he
  exact (div_pos_iff_of_pos_right (show 0 < ε from hε)).mp he

private theorem integral_exp_neg_div_tail {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∫ t in Ioi a, exp (-t) / t =
      (∫ t in a..1, exp (-t) / t) + ∫ t in Ioi 1, exp (-t) / t := by
  have hint : IntegrableOn (fun t ↦ exp (-t) / t) (Ioc a 1) :=
    ((continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id fun x
      (hx : x ∈ Icc a 1) ↦ (ha.trans_le hx.1).ne').integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← Ioc_union_Ioi_eq_Ioi ha', setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi hint integrableOn_exp_neg_div_Ioi, intervalIntegral.integral_of_le ha']

theorem eq_eulerMascheroni_add_log_log_add_integral {x : ℝ} (hx : 1 < x) :
    li x = eulerMascheroniConstant + log (log x) +
      ∫ t in (0 : ℝ)..log x, (exp t - 1) / t := by
  obtain ⟨ha, ha'⟩ := tendsto_cutoff (f := fun t ↦ -log (1 - t)) (by
    simpa [Pi.neg_def] using (((hasDerivAt_id' (0 : ℝ)).const_sub 1).log (by norm_num)).neg) (by simp)
  obtain ⟨hb, hb'⟩ := tendsto_cutoff (f := fun t ↦ log (1 + t)) (by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_add 1).log (by norm_num)) (by simp)
  have hr : Tendsto (fun ε ↦ -log (1 - ε) / log (1 + ε)) (𝓝[>] 0) (𝓝 1) := by
    have hh := ha'.div hb' one_ne_zero
    rw [div_one] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact div_div_div_cancel_right₀ (show 0 < ε from hε).ne' _ _
  refine lim_eq ((tendsto_pv_exp_div (log_pos hx) ha hb hr tendsto_const_nhds).congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (sub_pos.mpr hx)),
    ha.eventually (Ioo_mem_nhdsGT zero_lt_one)] with ε he hl
  obtain ⟨hε, hεx⟩ := lt_min_iff.mp he.2
  change _ = ∫ t in Ioc 0 x \ Ioo (1 - ε) (1 + ε), 1 / log t
  rw [truncate_eq he.1 hε (by linarith), integral_one_div_log_zero_eq_tail (sub_pos.mpr hε),
    integral_exp_neg_div_tail hl.1 hl.2.le,
    integral_one_div_log_eq_integral_exp_div (by linarith [he.1]) (zero_lt_one.trans hx)]

/-- The convergent power series of li in log x. -/
theorem eq_eulerMascheroni_add_log_log_add_tsum {x : ℝ} (hx : 1 < x) :
    li x = eulerMascheroniConstant + log (log x) +
      ∑' n : ℕ, (log x) ^ (n + 1) / ((↑(n + 1) : ℝ) * ↑(n + 1).factorial) := by
  rw [eq_eulerMascheroni_add_log_log_add_integral hx,
    (hasSum_integral_exp_sub_one_div (log x)).tsum_eq]

end li

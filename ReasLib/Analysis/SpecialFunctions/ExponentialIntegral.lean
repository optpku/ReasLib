/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# The exponential integral at a positive argument

The cutoffs on the two sides of zero may differ by a factor tending to one.
This permits the same principal-value calculation after a nonlinear change
of variables such as the logarithm.
-/

open Filter Topology MeasureTheory Set

namespace Real

/-- The singularity of the exponential difference quotient is removable. -/
theorem intervalIntegrable_exp_sub_one_div (a b c : ℝ) :
    IntervalIntegrable (fun t ↦ (exp (c * t) - 1) / t) volume a b := by
  have hc : ContinuousOn (dslope (fun x ↦ exp (c * x)) 0) univ :=
    (continuousOn_dslope univ_mem).mpr ⟨by fun_prop, by fun_prop⟩
  refine ((hc.mono (subset_univ (uIcc a b))).intervalIntegrable).congr_ae ?_
  filter_upwards [Measure.ae_ne _ 0] with t ht
  simp [dslope_of_ne _ ht, slope_def_field]

theorem integrableOn_exp_neg_div_Ioi :
    IntegrableOn (fun t ↦ exp (-t) / t) (Ioi 1) := by
  have he : IntegrableOn (fun t : ℝ ↦ exp (-t)) (Ioi 0) :=
    integrable_of_integral_eq_one integral_exp_neg_Ioi_zero
  refine (he.mono_set (Ioi_subset_Ioi zero_le_one)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (norm_of_nonneg (div_nonneg (exp_pos _).le (zero_le_one.trans hx.le))).le.trans
    (div_le_self (exp_pos _).le hx.le)

private theorem hasDerivAt_log_mul_exp_neg_sub (c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ log t * (exp (-t) - c))
      ((exp (-x) - c) / x - log x * exp (-x)) x := by
  convert! (hasDerivAt_log hx.ne').mul (((hasDerivAt_neg x).exp).sub_const c) using 1
  simp [div_eq_mul_inv, mul_comm, sub_eq_add_neg]

private theorem tendsto_log_mul_exp_neg_sub_one :
    Tendsto (fun t ↦ log t * (exp (-t) - 1)) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ ↦ log x * x) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  refine squeeze_zero_norm' ?_ (by simpa using h.norm)
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (show 0 < x from hx)]
  gcongr
  rw [abs_le]
  exact ⟨by linarith [one_sub_le_exp_neg x],
    by linarith [exp_le_one_iff.mpr (neg_nonpos.mpr hx.le), hx.out]⟩

private theorem tendsto_log_mul_exp_neg :
    Tendsto (fun t ↦ log t * exp (-t)) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ ↦ t * exp (-t)) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [norm_mul, Real.norm_of_nonneg (log_nonneg ht), Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (log_le_self (zero_le_one.trans ht)) (exp_pos _).le

/-- Integration by parts on either side of one. The subtracted constant
makes the logarithmic boundary term vanish at zero. -/
theorem eulerMascheroniConstant_eq_expIntegral_split :
    eulerMascheroniConstant =
      -(∫ t in (0 : ℝ)..1, (exp (-t) - 1) / t) - ∫ t in Ioi (1 : ℝ), exp (-t) / t := by
  have hγ := eulerMascheroniConstant_eq_neg_integral_log
  have hi : IntegrableOn (fun t ↦ log t * exp (-t)) (Ioi 0) := by
    by_contra hn
    rw [integral_undef hn, neg_zero] at hγ
    linarith [one_half_lt_eulerMascheroniConstant]
  have hl := hi.mono_set (Ioc_subset_Ioi_self (a := 1) (b := 0))
  have hr := hi.mono_set (Ioi_subset_Ioi zero_le_one)
  have hi₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hl
  have hi₂ : IntervalIntegrable (fun t ↦ (exp (-t) - 1) / t) volume 0 1 := by
    simpa using intervalIntegrable_exp_sub_one_div 0 1 (-1)
  have h₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun _ hx ↦ hasDerivAt_log_mul_exp_neg_sub 1 hx.1) (hi₂.sub hi₁)
    tendsto_log_mul_exp_neg_sub_one
    (show Tendsto (fun t ↦ log t * (exp (-t) - 1)) (𝓝[<] 1) (𝓝 0) from by
      simpa using (show ContinuousAt (fun t ↦ log t * (exp (-t) - 1)) 1 from
        by fun_prop (disch := norm_num)).continuousWithinAt (s := Iio 1) |>.tendsto)
  rw [intervalIntegral.integral_sub hi₂ hi₁,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one] at h₁
  have h₂ := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun t ↦ log t * exp (-t))
    (fun x (hx : x ∈ Ici (1 : ℝ)) ↦ by
      simpa using hasDerivAt_log_mul_exp_neg_sub 0 (zero_lt_one.trans_le hx))
    (integrableOn_exp_neg_div_Ioi.sub hr) tendsto_log_mul_exp_neg
  simp only [Pi.sub_apply] at h₂
  rw [integral_sub integrableOn_exp_neg_div_Ioi hr, log_one, zero_mul] at h₂
  rw [hγ, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hl hr,
    intervalIntegral.integral_of_le zero_le_one]
  linarith

/-- Vary the lower limit of an integrable interval towards its left endpoint. -/
theorem _root_.IntervalIntegrable.tendsto_integral_left_nhdsGT
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (hab : a < b) :
    Tendsto (fun x ↦ ∫ t in x..b, f t) (𝓝[>] a) (𝓝 (∫ t in a..b, f t)) := by
  have h := intervalIntegral.continuousOn_primitive_interval_left ((intervalIntegrable_iff').mp hf)
  refine (h a left_mem_uIcc).tendsto.mono_left ?_
  rw [uIcc_of_le hab.le, ← nhdsWithin_Ioo_eq_nhdsGT hab]
  exact nhdsWithin_mono a Ioo_subset_Icc_self

theorem integral_exp_div_split {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    ∫ t in a..b, exp (c * t) / t =
      (∫ t in a..b, (exp (c * t) - 1) / t) + (log b - log a) := by
  have hi : IntervalIntegrable (fun t ↦ t⁻¹) volume a b :=
    ((continuousOn_id (s := uIcc a b)).inv₀ (fun t ht ↦
      ((lt_min ha hb).trans_le ht.1).ne')).intervalIntegrable
  rw [← log_div hb.ne' ha.ne', ← integral_inv_of_pos ha hb,
    ← intervalIntegral.integral_add (intervalIntegrable_exp_sub_one_div _ _ _) hi]
  exact intervalIntegral.integral_congr fun x _ ↦ by rw [sub_div, one_div, sub_add_cancel]

/-- Independent truncations of the exponential integral. The omitted negative
tail is encoded by T, allowing both finite and infinite integration ranges.
A ratio of the two cutoffs tending to one cancels the logarithmic terms. -/
theorem tendsto_pv_exp_div {ι : Type*} {l : Filter ι} {a b T : ι → ℝ} {y : ℝ}
    (hy : 0 < y) (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l (𝓝[>] 0))
    (hab : Tendsto (fun i ↦ a i / b i) l (𝓝 1))
    (ht : Tendsto T l (𝓝 (∫ t in Ioi (1 : ℝ), exp (-t) / t))) :
    Tendsto (fun i ↦ -((∫ t in a i..1, exp (-t) / t) + T i) +
        ∫ t in b i..y, exp t / t) l
      (𝓝 (eulerMascheroniConstant + log y + ∫ t in (0 : ℝ)..y, (exp t - 1) / t)) := by
  have h₁ : IntervalIntegrable (fun t ↦ (exp (-t) - 1) / t) volume 0 1 := by
    simpa using intervalIntegrable_exp_sub_one_div 0 1 (-1)
  have h₂ : IntervalIntegrable (fun t ↦ (exp t - 1) / t) volume 0 y := by
    simpa using intervalIntegrable_exp_sub_one_div 0 y 1
  have h := ((((h₁.tendsto_integral_left_nhdsGT zero_lt_one).comp ha).neg.sub ht).add_const
    (log y)).add ((h₂.tendsto_integral_left_nhdsGT hy).comp hb)
  have h' := h.add (hab.log one_ne_zero)
  rw [log_one, add_zero, ← eulerMascheroniConstant_eq_expIntegral_split] at h'
  refine h'.congr' ?_
  filter_upwards [ha.eventually self_mem_nhdsWithin, hb.eventually self_mem_nhdsWithin] with i ai bi
  have hm := integral_exp_div_split (show 0 < a i from ai) zero_lt_one (-1)
  have hp := integral_exp_div_split (show 0 < b i from bi) hy 1
  simp only [one_mul, neg_one_mul, log_one] at hm hp
  simp only [Function.comp_apply, hm, hp, log_div (show 0 < a i from ai).ne'
    (show 0 < b i from bi).ne']
  ring

/-- The symmetric principal value with finite lower endpoint tending to −∞. -/
theorem pv_exp_div_eq_gamma_add_log_add_integral {y : ℝ} (hy : 0 < y) :
    lim ((𝓝[>] (0 : ℝ)).map (fun ε ↦
      (∫ u in (-1/ε)..(-ε), exp u / u) + ∫ u in ε..y, exp u / u)) =
    eulerMascheroniConstant + log y + ∫ u in (0 : ℝ)..y, (exp u - 1) / u := by
  have hr : Tendsto (fun ε : ℝ ↦ ε / ε) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t h ↦
      (div_self (show (0 : ℝ) < t from h).ne').symm)
  have hb : Tendsto (fun ε : ℝ ↦ 1 / ε) (𝓝[>] 0) atTop := by
    simpa only [one_div] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  refine lim_eq ((tendsto_pv_exp_div hy tendsto_id tendsto_id hr
    (intervalIntegral_tendsto_integral_Ioi 1 integrableOn_exp_neg_div_Ioi hb)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0 < ε := hε
  have hi (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      IntervalIntegrable (fun t ↦ exp (-t) / t) volume a b :=
    ((continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id fun t ht ↦
      (show 0 < t from ordConnected_Ioi.uIcc_subset ha hb ht).ne').intervalIntegrable
  simp only [id_eq]
  rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _ he one_pos)
    (hi 1 (1 / ε) one_pos (by positivity))]
  congr 1
  have h := intervalIntegral.integral_comp_neg (fun t ↦ exp t / t) (a := ε) (b := 1 / ε)
  simpa only [neg_div, div_neg, intervalIntegral.integral_neg] using h


/-- The exponential series with the constant term removed. -/
theorem hasSum_exp_sub_one (u : ℝ) :
    HasSum (fun n : ℕ ↦ u ^ (n + 1) / (n + 1).factorial) (exp u - 1) := by
  have h := NormedSpace.expSeries_div_hasSum_exp u
  rw [← hasSum_nat_add_iff' 1] at h
  simpa [exp_eq_exp_ℝ] using h

/-- Power series for the regular part of the exponential integral.
Stating the result as a sum supplies absolute convergence as well. -/
theorem hasSum_integral_exp_sub_one_div (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ (n + 1) / ((↑(n + 1) : ℝ) * ↑(n + 1).factorial))
      (∫ t in (0 : ℝ)..x, (exp t - 1) / t) := by
  let f : ℕ → C(ℝ, ℝ) := fun n ↦
    ⟨fun t ↦ t ^ n / (n + 1).factorial, (continuous_pow n).div_const _⟩
  have hs : Summable (fun n ↦
      ‖(f n).restrict ↑(⟨uIcc 0 x, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖) := by
    refine (summable_pow_div_factorial |x|).of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
    intro n
    rw [ContinuousMap.norm_le _ (by positivity)]
    rintro ⟨t, ht⟩
    have ht' : |t| ≤ |x| := by
      rcases mem_uIcc.mp ht with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact (abs_of_nonneg h).le.trans (h'.trans (le_abs_self _))
      · rw [abs_of_nonpos h']
        exact (neg_le_neg h).trans (neg_le_abs _)
    simp only [f, ContinuousMap.restrict_apply, ContinuousMap.coe_mk, Real.norm_eq_abs,
      abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg' (α := ℝ) (n + 1).factorial)]
    gcongr
    exact Nat.le_succ n
  have ha (n : ℕ) : ∫ t in (0 : ℝ)..x, f n t =
      x ^ (n + 1) / ((↑(n + 1) : ℝ) * ↑(n + 1).factorial) := by
    simp only [f, ContinuousMap.coe_mk, intervalIntegral.integral_div, integral_pow,
      zero_pow (Nat.succ_ne_zero n), sub_zero, div_div]
    push_cast
    rfl
  simp_rw [← ha]
  have h := intervalIntegral.hasSum_intervalIntegral_of_summable_norm hs
  convert! h using 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [Measure.ae_ne _ 0] with t ht _
  have ht' := (hasSum_exp_sub_one t).div_const t
  exact (ht'.congr_fun fun n ↦ by simp only [f, ContinuousMap.coe_mk, pow_succ]; field_simp).tsum_eq.symm

/-- The truncation error is at most the first omitted term times exp x. -/
theorem integral_exp_sub_one_div_remainder {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    (∫ t in (0 : ℝ)..x, (exp t - 1) / t) -
      ∑ n ∈ Finset.range N, x ^ (n + 1) / ((↑(n + 1) : ℝ) * ↑(n + 1).factorial)
      ∈ Icc (0 : ℝ) (x ^ (N + 1) / ((↑(N + 1) : ℝ) * ↑(N + 1).factorial) * exp x) := by
  have hs := (hasSum_nat_add_iff' N).mpr (hasSum_integral_exp_sub_one_div x)
  have he := NormedSpace.expSeries_div_hasSum_exp x
  rw [← exp_eq_exp_ℝ] at he
  refine ⟨?_, hasSum_le ?_ hs (he.mul_left _)⟩
  · rw [← hs.tsum_eq]
    exact tsum_nonneg fun n ↦ by positivity
  intro n
  rw [show n + N + 1 = N + 1 + n by omega, pow_add, div_mul_div_comm, mul_assoc]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact_mod_cast Nat.le_add_right (N + 1) n
  · have hd : (N + 1).factorial * n.factorial ∣ (N + 1 + n).factorial := by
      simpa using Nat.factorial_mul_factorial_dvd_factorial (Nat.le_add_right (N + 1) n)
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) hd

end Real

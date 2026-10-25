module

public import ReasLib.MeasureTheory.Integral.UniformConvergence
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

open scoped Topology Interval BigOperators

section Chap03
section Section06

/- Helper for Theorem 3.6: canonical replacements for the original implementation facts.
`helperForTheorem_3_6_eventually_norm_sub_le_on_uIoc` is the restriction of
`Metric.tendstoUniformlyOn_iff` along `Set.uIoc_subset_uIcc` and `Set.uIcc_of_lt`.
`helperForTheorem_3_6_ae_tendsto_on_uIoc` is `TendstoUniformlyOn.tendsto_at` followed by
`MeasureTheory.ae_restrict_of_forall_mem` on the same interval.
`helperForTheorem_3_6_intervalIntegrable_limit` is now
`IntervalIntegrable.of_tendstoUniformlyOn_Icc`.
`helperForTheorem_3_6_tendsto_intervalIntegral` is now
`intervalIntegral.tendsto_integral_of_tendstoUniformlyOn_Icc`. -/

/-- Theorem 3.6: Let `a < b` be real numbers. For each integer `n ≥ 1`, let
`f^{(n)} : [a,b] → ℝ` be Riemann integrable, and assume that `f^{(n)} → f` uniformly
on `[a,b]`. Then `f` is Riemann integrable and
`lim_{n→∞} ∫_{[a,b]} f^{(n)} = ∫_{[a,b]} f`. -/
theorem uniformLimit_intervalIntegral
    {a b : ℝ} (_hab : a < b) {fseq : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h_integrable : ∀ n, IntervalIntegrable (fseq n) (μ := MeasureTheory.volume) a b)
    (h_unif : TendstoUniformlyOn fseq f Filter.atTop (Set.Icc a b)) :
    IntervalIntegrable f (μ := MeasureTheory.volume) a b ∧
      Filter.Tendsto (fun n => ∫ x in a..b, fseq n x) Filter.atTop
        (𝓝 (∫ x in a..b, f x)) := by
  exact intervalIntegral.integrable_and_tendsto_integral_of_tendstoUniformlyOn_Icc
    _hab.le h_integrable h_unif

/- Theorem 3.7: [Interchange of limit and integral under uniform convergence]
Let `[a,b]` be a compact interval in `ℝ`. If `f^{(n)}` are Riemann-integrable on `[a,b]`
and converge uniformly to `f` on `[a,b]`, then `f` is Riemann-integrable and
`lim_{n→∞} ∫_a^b f^{(n)} = ∫_a^b f`.
Original declaration: `uniformLimit_intervalIntegral_interchange`. -/
#check (intervalIntegral.integrable_and_tendsto_integral_of_tendstoUniformlyOn_Icc :
  ∀ {a b : ℝ}, a ≤ b → ∀ {fseq : ℕ → ℝ → ℝ} {f : ℝ → ℝ},
    (∀ n, IntervalIntegrable (fseq n) (μ := MeasureTheory.volume) a b) →
    TendstoUniformlyOn fseq f Filter.atTop (Set.Icc a b) →
    IntervalIntegrable f (μ := MeasureTheory.volume) a b ∧
      Filter.Tendsto (fun n => ∫ x in a..b, fseq n x) Filter.atTop
        (𝓝 (∫ x in a..b, f x)))

/- Helper for Theorem 3.8: canonical replacements for the original implementation facts.
`helperForTheorem_3_8_intervalIntegrable_partialSums` is `IntervalIntegrable.sum` specialized
to `Finset.range n`, with `Finset.sum_fn`.
`helperForTheorem_3_8_intervalIntegral_partialSums` is `intervalIntegral.integral_finsetSum`.
`helperForTheorem_3_8_tendsto_integral_partials` is `Filter.Tendsto.congr`.
`helperForTheorem_3_8_hasSumConditional_of_tendsto_range` follows from
`SummationFilter.conditional_filter_eq_map_range` and `Filter.tendsto_map'`.
`helperForTheorem_3_8_intervalIntegral_hasSumConditional` has the same statement as the
series theorem checked below and is consolidated into that theorem.
`helperForTheorem_3_8_hasSum_of_summable_unconditional` follows from
`Summable.hasSum_iff_tendsto_nat` and the conditional-filter identity, under its original
additional unconditional `Summable` hypothesis. -/

/- Theorem 3.8: Let `a < b` and let `f^{(n)}` be Riemann-integrable on `[a,b]`.
Assume the series `∑ f^{(n)}(x)` converges uniformly on `[a,b]` to `s(x)`. Then `s`
is Riemann-integrable on `[a,b]` and
`∫_{[a,b]} s = ∑_{n=1}^∞ ∫_{[a,b]} f^{(n)}`.
Original declaration: `uniformSeries_intervalIntegral`. -/
#check (intervalIntegral.integrable_and_hasSum_integral_of_tendstoUniformlyOn :
  ∀ {a b : ℝ}, a < b → ∀ {fseq : ℕ → ℝ → ℝ} {s : ℝ → ℝ},
    (∀ n, IntervalIntegrable (fseq n) (μ := MeasureTheory.volume) a b) →
    TendstoUniformlyOn
      (fun n x => (Finset.range n).sum (fun i => fseq i x))
      s Filter.atTop (Set.Icc a b) →
    IntervalIntegrable s (μ := MeasureTheory.volume) a b ∧
      HasSum (fun n => ∫ x in a..b, fseq n x) (∫ x in a..b, s x)
        (L := SummationFilter.conditional ℕ))

/- Helper for Example 3.6.3 : canonical replacements for the original series identities.
`helperForExample_3_6_3_hasSum_power_div` follows from
`Real.hasSum_pow_div_log_of_abs_lt_one`, `abs_of_pos`, and `HasSum.zero_add`, since the
zeroth term is zero.
`helperForExample_3_6_3_tsum_shift_pow_div` is `Summable.sum_add_tsum_nat_add` at index one,
simplified with `Finset.sum_range_one`. -/

/-- Example 3.6.3 : For every real number `r` with `0 < r < 1`, the identity
`-log(1-r) = ∑_{n=0}^∞ r^{n+1}/(n+1)` holds. -/
theorem log_one_sub_eq_tsum_power_div
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    -Real.log (1 - r) = ∑' n : ℕ, r ^ (n + 1) / (n + 1) := by
  exact (Real.hasSum_pow_div_log_of_abs_lt_one (by simpa [abs_of_pos hr0] using hr1)).tsum_eq.symm

end Section06
end Chap03

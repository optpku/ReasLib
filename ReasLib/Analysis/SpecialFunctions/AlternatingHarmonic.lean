/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Complex.AbelLimit

/-!
# The alternating harmonic series

The ordered partial sums of `(-1)^n / (n + 1)` converge to
`Real.log 2`. Abel's limit theorem identifies the limit from the
power series for the logarithm. The absolute values form the divergent
harmonic series, so the convergence is conditional. The module also
gives conditional summability for the opposite sign convention.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Chapter 2, Section 2.6.
-/

@[expose] public section

open scoped Topology

namespace Real

/-- The absolute value of an alternating harmonic term is the corresponding reciprocal positive integer. -/
private lemma abs_alternating_harmonic_term
    (n : ℕ) :
    |(-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)| = (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  have hdenNonneg : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
  calc
    |(-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)|
        = |(-1 : ℝ) ^ n| / |((n + 1 : ℕ) : ℝ)| := by rw [abs_div]
    _ = (1 : ℝ) / |((n + 1 : ℕ) : ℝ)| := by simp
    _ = (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by rw [abs_of_nonneg hdenNonneg]

/-- Unconditional summability of the alternating harmonic series implies summability of the harmonic series. -/
private lemma alternating_harmonic_summable_imp_harmonic_summable :
    Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) →
      Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
  intro hAlt
  have hAbs : Summable (fun n : ℕ => |(-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)|) := hAlt.abs
  have hShiftHarmonic : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    refine hAbs.congr ?_
    intro n
    simpa using abs_alternating_harmonic_term n
  exact (summable_nat_add_iff 1).1 (by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using hShiftHarmonic)

/-- The alternating harmonic series is not unconditionally summable in the real numbers. -/
lemma not_summable_alternating_harmonic :
    ¬ Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) := by
  intro hAlt
  exact Real.not_summable_one_div_natCast
    (alternating_harmonic_summable_imp_harmonic_summable hAlt)

/-- The ordered alternating harmonic partial sums converge to a real limit. -/
private lemma alternating_harmonic_partial_sums_tendsto_some_limit :
    ∃ l : ℝ, Filter.Tendsto
      (fun n : ℕ => ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i / ((i + 1 : ℕ) : ℝ))
      Filter.atTop (nhds l) := by
  have hAntitone : Antitone (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    intro m n hmn
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
      (Nat.one_div_le_one_div (α := ℝ) hmn)
  have hZero : Filter.Tendsto
      (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ))
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1))
          Filter.atTop (nhds (0 : ℝ)))
  obtain ⟨l, hl⟩ := Antitone.tendsto_alternating_series_of_tendsto_zero hAntitone hZero
  refine ⟨l, ?_⟩
  convert hl using 1 with n
  simp [div_eq_mul_inv]

/-- The ordered alternating harmonic partial sums converge to the natural logarithm of two. -/
theorem tendsto_sum_range_alternating_harmonic :
    Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ))
      Filter.atTop
      (nhds (Real.log 2)) := by
  obtain ⟨l, hlim⟩ := alternating_harmonic_partial_sums_tendsto_some_limit
  have hAbel :
      Filter.Tendsto
        (fun x : ℝ => ∑' n : ℕ, ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * x ^ n)
        (𝓝[<] (1 : ℝ))
        (nhds l) := by
    exact Real.tendsto_tsum_powerSeries_nhdsWithin_lt hlim
  have hAbelLog :
      Filter.Tendsto
        (fun x : ℝ => Real.log (1 + x) / x)
        (𝓝[<] (1 : ℝ))
        (nhds l) := by
    refine hAbel.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hx_ne : x ≠ 0 := ne_of_gt hx_pos
    have hx_abs_neg : |(-x : ℝ)| < 1 := by
      rw [abs_neg, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    have hHasSumScaled :
        HasSum
          (fun n : ℕ => ((-x : ℝ)⁻¹) * ((-x : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)))
          (((-x : ℝ)⁻¹) * (-Real.log (1 - (-x : ℝ)))) := by
      simpa using
        (Real.hasSum_pow_div_log_of_abs_lt_one (x := -x) hx_abs_neg).mul_left ((-x : ℝ)⁻¹)
    have hSeriesEq :
        (∑' n : ℕ, ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * x ^ n) = Real.log (1 + x) / x := by
      calc
        (∑' n : ℕ, ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * x ^ n)
            = ∑' n : ℕ, ((-x : ℝ)⁻¹) * ((-x : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
                apply tsum_congr
                intro n
                have hnegx_ne : (-x : ℝ) ≠ 0 := neg_ne_zero.mpr hx_ne
                calc
                  ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * x ^ n
                      = (((-1 : ℝ) ^ n) * x ^ n) / ((n + 1 : ℕ) : ℝ) := by ring
                  _ = ((-x : ℝ) ^ n) / ((n + 1 : ℕ) : ℝ) := by
                        congr 1
                        simpa [neg_mul, one_mul] using (mul_pow (-1 : ℝ) x n).symm
                  _ = ((-x : ℝ)⁻¹) * ((-x : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
                        rw [pow_succ]
                        field_simp [hnegx_ne]
        _ = ((-x : ℝ)⁻¹) * (-Real.log (1 - (-x : ℝ))) := hHasSumScaled.tsum_eq
        _ = Real.log (1 + x) / x := by
              calc
                ((-x : ℝ)⁻¹) * (-Real.log (1 - (-x : ℝ)))
                    = (-(x⁻¹)) * (-Real.log (1 + x)) := by simp
                _ = x⁻¹ * Real.log (1 + x) := by ring
                _ = Real.log (1 + x) / x := by
                      rw [div_eq_mul_inv, mul_comm]
    exact hSeriesEq
  have hLogCont :
      Filter.Tendsto
        (fun x : ℝ => Real.log (1 + x) / x)
        (𝓝[<] (1 : ℝ))
        (nhds (Real.log 2)) := by
    have hContAt :
        ContinuousAt (fun x : ℝ => Real.log (1 + x) / x) (1 : ℝ) := by
      refine ((Real.continuousAt_log (by norm_num : (1 + (1 : ℝ)) ≠ 0)).comp ?_).div
        continuousAt_id (by norm_num)
      simpa using! (continuousAt_const.add continuousAt_id)
    have hNhd :
        Filter.Tendsto
          (fun x : ℝ => Real.log (1 + x) / x)
          (nhds (1 : ℝ))
          (nhds (Real.log 2)) := by
      convert hContAt.tendsto using 1
      norm_num
    exact hNhd.mono_left (tendsto_nhdsWithin_of_tendsto_nhds fun _ h => h)
  have hl : l = Real.log 2 := tendsto_nhds_unique hAbelLog hLogCont
  simpa [hl] using hlim

/-- The one-based alternating harmonic series is conditionally summable, while its
norm series is not unconditionally summable. -/
lemma alternating_harmonic_conditional :
    Summable (L := SummationFilter.conditional ℕ)
      (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / (n + 1)) ∧
      ¬ Summable (L := SummationFilter.unconditional ℕ)
        (fun n : ℕ => ‖(-1 : ℝ) ^ (n + 1) / (n + 1)‖) := by
  have hterm (n : ℕ) :
      (-1 : ℝ) ^ (n + 1) / (n + 1) =
        -((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) := by
    simp [pow_succ, Nat.cast_add, Nat.cast_one, neg_div]
  constructor
  · refine ⟨-Real.log 2, ?_⟩
    have hlim' : Filter.Tendsto
        (fun N : ℕ => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ (n + 1) / (n + 1))
        Filter.atTop (𝓝 (-Real.log 2)) := by
      simpa only [hterm, Finset.sum_neg_distrib] using
        tendsto_sum_range_alternating_harmonic.neg
    simpa only [HasSum, SummationFilter.conditional_filter_eq_map_range,
      Filter.tendsto_map'_iff, Function.comp_def] using hlim'
  · intro hnorm
    have hsum : Summable (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / (n + 1)) := hnorm.of_norm
    apply not_summable_alternating_harmonic
    simpa only [hterm, neg_neg] using hsum.neg

end Real

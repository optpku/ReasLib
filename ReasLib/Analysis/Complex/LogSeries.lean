/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The complex logarithm series on the unit circle

For `‖q‖ = 1` and `q ≠ 1`, the ordered partial sums of
`∑_{n ≥ 1} q^n / n` converge to the negative principal logarithm of `1 - q`.
Bounded geometric partial sums give convergence, and Abel's limit theorem
identifies the sum by approaching radially from inside the disk.
-/

open scoped Topology

namespace Complex

/-- Unit-modulus geometric partial sums with ratio `q ≠ 1` are
uniformly bounded by `2 / ‖1 - q‖`. -/
private lemma norm_sum_range_pow_succ_le {q : ℂ} (hq_norm : ‖q‖ = 1) (hq_ne : q ≠ 1)
    (N : ℕ) :
    ‖∑ i ∈ Finset.range N, q ^ (i + 1)‖ ≤ 2 / ‖1 - q‖ := by
  -- Pull out one factor of `q` so the remaining sum is the standard geometric series.
  have hshift : ∑ i ∈ Finset.range N, q ^ (i + 1) = q * ∑ i ∈ Finset.range N, q ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [pow_succ']
  have hgeom : ∑ i ∈ Finset.range N, q ^ i = (q ^ N - 1) / (q - 1) := geom_sum_eq hq_ne N
  have hpow_norm : ‖q ^ N‖ = 1 := by
    rw [Complex.norm_pow, hq_norm, one_pow]
  have hnum : ‖q ^ N - 1‖ ≤ 2 := by
    calc
      ‖q ^ N - 1‖ ≤ ‖q ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hpow_norm, norm_one]; norm_num
  calc
    ‖∑ i ∈ Finset.range N, q ^ (i + 1)‖ = ‖q‖ * ‖∑ i ∈ Finset.range N, q ^ i‖ := by
      rw [hshift, Complex.norm_mul]
    _ = ‖(q ^ N - 1) / (q - 1)‖ := by rw [hq_norm, one_mul, hgeom]
    _ = ‖q ^ N - 1‖ / ‖q - 1‖ := by rw [Complex.norm_div]
    _ ≤ 2 / ‖q - 1‖ := by gcongr
    _ = 2 / ‖1 - q‖ := by rw [norm_sub_rev]

/-- For a unit-modulus ratio `q ≠ 1`, the ordered partial sums of the logarithm series
with terms `q^(n+1)/(n+1)` converge to the negative principal logarithm of `1 - q`. -/
public theorem tendsto_sum_range_pow_succ_div_succ {q : ℂ} (hq_norm : ‖q‖ = 1)
    (hq_ne : q ≠ 1) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, q ^ (n + 1) / ((n + 1 : ℕ) : ℂ))
      Filter.atTop (nhds (-Complex.log (1 - q))) := by
  let a : ℕ → ℂ := fun n ↦ q ^ (n + 1) / ((n + 1 : ℕ) : ℂ)
  have hanti : Antitone fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) := by
    intro m n hmn
    have hmn' : (m + 1 : ℝ) ≤ n + 1 := by
      have hm : (m : ℝ) ≤ n := by exact_mod_cast hmn
      nlinarith
    simpa [one_div] using
      (one_div_le_one_div_of_le
      (by positivity : 0 < (m + 1 : ℝ))
      hmn')
  have hzero :
      Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) Filter.atTop (nhds 0) := by
    have hnat :
        Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp hnat
  have hcauchy_raw :
      CauchySeq
        (fun N : ℕ ↦
          ∑ n ∈ Finset.range N, ((n + 1 : ℝ)⁻¹) • q ^ (n + 1)) :=
    hanti.cauchySeq_series_mul_of_tendsto_zero_of_bounded hzero
      (norm_sum_range_pow_succ_le hq_norm hq_ne)
  have hcauchy :
      CauchySeq (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n) := by
    convert hcauchy_raw using 1
    funext N
    refine Finset.sum_congr rfl ?_
    intro n hn
    simp [a, div_eq_mul_inv, mul_comm]
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy
  have habel :
      Filter.Tendsto
        (fun x : ℝ ↦ ∑' n : ℕ, a n * (x : ℂ) ^ n)
        (𝓝[<] (1 : ℝ)) (nhds l) := by
    have habel' := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hl
    rw [Filter.tendsto_map'_iff] at habel'
    simpa [Function.comp_def] using habel'
  let r : ℕ → ℝ := fun N ↦ 1 - 1 / (N + 2 : ℝ)
  have hr_to_one_real : Filter.Tendsto r Filter.atTop (nhds (1 : ℝ)) := by
    have hnat :
        Filter.Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2)
    simpa [r, sub_eq_add_neg] using
      (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hnat))
  have hr_tendsto :
      Filter.Tendsto r Filter.atTop (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within r hr_to_one_real ?_
    exact Filter.Eventually.of_forall fun N ↦ by
      have : (0 : ℝ) < 1 / (N + 2 : ℝ) := by positivity
      simpa [r] using sub_lt_self (1 : ℝ) this
  have hpower :
      Filter.Tendsto (fun N : ℕ ↦ ∑' n : ℕ, a n * (r N : ℂ) ^ n) Filter.atTop (nhds l) :=
    habel.comp hr_tendsto
  have hcontinuous_ofReal : ContinuousAt (fun x : ℝ ↦ (x : ℂ)) 1 :=
    Complex.continuous_ofReal.continuousAt
  have hr_to_one :
      Filter.Tendsto (fun N : ℕ ↦ (r N : ℂ)) Filter.atTop (nhds (1 : ℂ)) :=
    hcontinuous_ofReal.tendsto.comp hr_to_one_real
  have hmul_limit :
      Filter.Tendsto
        (fun N : ℕ ↦ (r N : ℂ) * ∑' n : ℕ, a n * (r N : ℂ) ^ n)
        Filter.atTop (nhds l) := by
    simpa using hr_to_one.mul hpower
  have hslit : 1 - q ∈ Complex.slitPlane := by
    have hre_le : q.re ≤ 1 := hq_norm ▸ Complex.re_le_norm q
    have hre_lt : q.re < 1 := by
      refine lt_of_le_of_ne hre_le ?_
      intro hre
      have him_sq := Complex.sq_norm_sub_sq_re q
      rw [hq_norm, hre] at him_sq
      have him : q.im = 0 := by nlinarith
      apply hq_ne
      exact Complex.ext (by simpa using hre) (by simpa using him)
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using sub_pos.mpr hre_lt))
  have hlog_limit :
      Filter.Tendsto
        (fun N : ℕ ↦ -Complex.log (1 - (r N : ℂ) * q))
        Filter.atTop
        (nhds (-Complex.log (1 - q))) := by
    -- The logarithm branch stays stable because the limiting boundary point lies in the slit plane.
    have hinside :
        Filter.Tendsto (fun N : ℕ ↦ 1 - (r N : ℂ) * q) Filter.atTop (nhds (1 - q)) := by
      simpa using tendsto_const_nhds.sub (hr_to_one.mul tendsto_const_nhds)
    exact (Filter.Tendsto.clog hinside hslit).neg
  have hmul_limit' :
      Filter.Tendsto
        (fun N : ℕ ↦ -Complex.log (1 - (r N : ℂ) * q))
        Filter.atTop (nhds l) := by
    convert hmul_limit using 1
    ext N
    have hr_pos : 0 < r N := by
      have hle : (1 : ℝ) / (N + 2 : ℝ) ≤ 1 / 2 := by
        have hden : (2 : ℝ) ≤ N + 2 := by
          have hN : (0 : ℝ) ≤ N := by positivity
          nlinarith
        exact one_div_le_one_div_of_le (by positivity) hden
      nlinarith [hle]
    have hr_ne : (r N : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
    have hr_lt : r N < 1 := by
      have hpos : (0 : ℝ) < 1 / (N + 2 : ℝ) := by positivity
      simpa [r] using sub_lt_self (1 : ℝ) hpos
    have hnorm : ‖((r N : ℂ) * q)‖ < 1 := by
      calc
        ‖((r N : ℂ) * q)‖ = ‖(r N : ℂ)‖ * ‖q‖ := by rw [Complex.norm_mul]
        _ = r N := by rw [hq_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        _ < 1 := hr_lt
    have hs :
        HasSum (fun n : ℕ ↦ (((r N : ℂ) * q) ^ n) / (n : ℂ))
          (-Complex.log (1 - (r N : ℂ) * q)) :=
      Complex.hasSum_taylorSeries_neg_log hnorm
    have hs_shift :
        HasSum
          (fun n : ℕ ↦ (((r N : ℂ) * q) ^ (n + 1)) / ((n + 1 : ℕ) : ℂ))
          (-Complex.log (1 - (r N : ℂ) * q)) := by
      simpa using (hasSum_nat_add_iff' 1).mpr hs
    have hs_div :
        HasSum
          (fun n : ℕ ↦
            ((((r N : ℂ) * q) ^ (n + 1)) / ((n + 1 : ℕ) : ℂ)) / (r N : ℂ))
          ((-Complex.log (1 - (r N : ℂ) * q)) / (r N : ℂ)) :=
      hs_shift.div_const (r N : ℂ)
    have hs_a :
        HasSum
          (fun n : ℕ ↦ a n * (r N : ℂ) ^ n)
          ((-Complex.log (1 - (r N : ℂ) * q)) / (r N : ℂ)) := by
      convert hs_div using 1
      ext n
      have hn_ne : (((n + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      dsimp [a]
      field_simp [hr_ne, hn_ne]
      ring_nf
    rw [hs_a.tsum_eq]
    field_simp [hr_ne]
  have hl_eq :
      l = -Complex.log (1 - q) := tendsto_nhds_unique hmul_limit' hlog_limit
  change Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n) Filter.atTop
    (nhds (-Complex.log (1 - q)))
  exact hl_eq ▸ hl

end Complex

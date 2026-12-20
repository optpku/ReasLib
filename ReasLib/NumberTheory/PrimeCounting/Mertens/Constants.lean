/-
Source: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
-/

module

public import ReasLib.NumberTheory.PrimeCounting.Mertens.Second
public import ReasLib.Analysis.Tauberian.LogarithmicSums
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Constants in the logarithmic prime sums

The double logarithm in both prime sums leads to the same logarithmic
singularity of the corresponding Dirichlet series. For von Mangoldt
weights the residue of the zeta function fixes the constant. For prime
weights we obtain the finite part of the prime zeta function at one.

-/

@[expose] public section

namespace Mertens

open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log

/-- Identification of the constant by the logarithmic singularity of zeta. -/
theorem logWeightConstant_vonMangoldt : logWeightConstant E₁Λ = eulerMascheroniConstant := by
  have hsum : Tendsto (fun t : ℝ ↦ (∑ n ∈ Icc 1 ⌊t⌋₊, Λ n / (n * log n)) -
      1 * log (log t)) atTop (𝓝 (logWeightConstant E₁Λ)) := by
    simp only [one_mul]
    exact tendsto_sub_nhds_zero_iff.mp ((isLittleO_one_iff ℝ).mp E₂Λ.bound')
  have ht := tendsto_tsum_div_rpow_add_log (f := fun n ↦ Λ n / (n * log n))
    (fun n ↦ div_nonneg vonMangoldt_nonneg (by positivity)) hsum
  have ha : Tendsto (fun s : ℝ ↦ s + 1) (𝓝[>] 0) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((show Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).add_const 1)
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact lt_add_of_pos_left _ hs
  have hz := ((isLittleO_one_iff ℝ).mp
    log_riemannZeta_add_log_sub_isLittleO_ofReal).comp ha
  simp only [one_mul] at ht
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique ht (hz.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  simp only [Function.comp_apply, add_sub_cancel_right, log_riemannZeta_eq (by linarith :
    1 < s + 1)]
  congr 1
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn]
  rw [rpow_add_one (by positivity), div_div]
  ring_nf

theorem tendsto_sum_mangoldt_div_sub_log_log :
    Tendsto (fun t : ℝ ↦ (∑ n ∈ Ioc 0 ⌊t⌋₊, Λ n / (n * log n)) - log (log t))
      atTop (𝓝 eulerMascheroniConstant) := by
  rw [← logWeightConstant_vonMangoldt]
  exact tendsto_sub_nhds_zero_iff.mp ((isLittleO_one_iff ℝ).mp E₂Λ.bound')

theorem tendsto_primeZeta_add_log :
    Tendsto (fun s : ℝ ↦ (∑' p : Nat.Primes, 1 / (p : ℝ) ^ (s + 1)) + log s)
      (𝓝[>] 0) (𝓝 (meisselMertensConstant - eulerMascheroniConstant)) := by
  have ht := tendsto_tsum_div_rpow_add_log (f := fun n ↦ if n.Prime then (1 : ℝ) / n else 0)
    (c := meisselMertensConstant) (A := 1)
    (fun n ↦ by split <;> positivity) (by
      simp only [one_mul, ← sum_filter]
      exact tendsto_sum_prime_div_sub_log_log)
  simp only [one_mul] at ht
  refine ht.congr' ?_
  filter_upwards with s
  congr 1
  change _ = ∑' p : {p : ℕ // p.Prime}, 1 / (p : ℝ) ^ (s + 1)
  refine Eq.trans ?_ (tsum_subtype {p : ℕ | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n ^ (s + 1))).symm
  refine tsum_congr fun n ↦ ?_
  by_cases hp : n.Prime
  · have := hp.ne_zero
    rw [Set.indicator_of_mem (show n ∈ {p : ℕ | p.Prime} from hp), ite_eq_left hp,
      rpow_add_one (by positivity), div_div, mul_comm]
  rw [Set.indicator_of_notMem (show n ∉ {p : ℕ | p.Prime} from hp), ite_eq_right hp, zero_div]

/-- Contribution of prime powers of exponent at least two. -/
noncomputable def primePowerWeight (n : ℕ) : ℝ :=
  if n.Prime then 0 else Λ n / (n * log n)

theorem hasSum_primePowerWeight :
    HasSum primePowerWeight (eulerMascheroniConstant - meisselMertensConstant) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ ?_) _).mpr
  · apply (tendsto_add_atTop_iff_nat 1).mp
    refine ((tendsto_sum_mangoldt_div_sub_log_log.sub tendsto_sum_prime_div_sub_log_log).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards with n
    simp only [Function.comp_apply, Nat.floor_natCast, sub_sub_sub_cancel_right,
      Nat.range_succ_eq_Icc_zero, ← add_sum_Ioc_eq_sum_Icc n.zero_le,
      show primePowerWeight 0 = 0 by simp [primePowerWeight], zero_add, sum_filter,
      ← sum_sub_distrib]
    refine sum_congr rfl fun d _ ↦ ?_
    unfold primePowerWeight
    split_ifs with hd
    · rw [vonMangoldt_apply_prime hd]
      have := (log_pos (show 1 < (d : ℝ) by exact_mod_cast hd.one_lt)).ne'
      field
    exact sub_zero _
  · unfold primePowerWeight
    split
    · exact le_rfl
    exact div_nonneg vonMangoldt_nonneg (by positivity)

lemma hasSum_log_one_sub_one_div_prime {p : ℕ} (hp : p.Prime) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) / (( n + 1) * p ^ (n + 1))) (log (1 - 1 / p)) := by
  convert! Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 / p) _|>.neg using 1
  · ext
    rw [div_pow, one_pow, div_div]
    ring
  · ring
  · simp only [one_div, abs_inv, Nat.abs_cast]
    exact inv_lt_one_of_one_lt₀ (mod_cast hp.one_lt)

/-- Expanding the logarithm identifies the excess from higher prime powers. -/
theorem meisselMertensConstant_eq_eulerMascheroni_add_tsum :
    meisselMertensConstant = eulerMascheroniConstant +
      ∑' p : ℕ, if p.Prime then log (1 - 1 / p) + 1 / p else 0 := by
  have hp : ∑' p : Nat.Primes, primePowerWeight p = 0 := by
    convert! tsum_zero with p
    exact ite_eq_left p.property
  have hi : Function.support primePowerWeight ⊆ {n | IsPrimePow n} := by
    intro n hn
    simp only [Function.mem_support, primePowerWeight] at hn
    exact vonMangoldt_ne_zero_iff.mp fun h ↦ hn (by simp [h])
  have eq := hasSum_primePowerWeight.tsum_eq.symm.trans
    (tsum_eq_tsum_primes_add_tsum_primes_of_support_subset_prime_powers
      hasSum_primePowerWeight.summable hi)
  rw [hp, zero_add] at eq
  apply sub_eq_iff_eq_add'.mp
  rw [← neg_sub, eq, ← tsum_neg]
  refine (tsum_subtype {p : ℕ | p.Prime}
    (fun p ↦ -∑' k : ℕ, primePowerWeight (p ^ (k + 2)))).trans (tsum_congr fun n ↦ ?_)
  by_cases hn : n.Prime
  · rw [Set.indicator_of_mem (show n ∈ {p : ℕ | p.Prime} from hn), ite_eq_left hn,
      ← (hasSum_log_one_sub_one_div_prime hn).tsum_eq,
      (hasSum_log_one_sub_one_div_prime hn).summable.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, pow_one, one_mul]
    rw [← tsum_neg, neg_div, neg_add_eq_sub, sub_add_cancel]
    refine tsum_congr fun k ↦ ?_
    have hnot : ¬(n ^ (k + 2)).Prime := Nat.Prime.not_prime_pow (by omega)
    rw [primePowerWeight, ite_eq_right hnot, vonMangoldt_apply_pow (by omega),
      vonMangoldt_apply_prime hn, Nat.cast_pow, log_pow]
    have := (log_pos (show 1 < (n : ℝ) by exact_mod_cast hn.one_lt)).ne'
    push_cast
    field
  rw [Set.indicator_of_notMem (show n ∉ {p : ℕ | p.Prime} from hn), ite_eq_right hn]

end Mertens

/-
Source: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
-/

module

public import ReasLib.NumberTheory.PrimeCounting.Mertens.Constants
public import Mathlib.NumberTheory.Primorial

/-!
# Mertens' product theorem

The logarithmic correction at a prime `p` is bounded by
`1 / (p - 1) - 1 / p`. Summing this telescoping majorant gives a tail
bounded by `1 / ⌊x⌋`. The product over primes also gives the asymptotic
density of units modulo primorials.

-/

@[expose] public section

namespace Mertens

open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log

noncomputable def logCorrection (n : ℕ) :=
  if n.Prime then log (1 - 1 / n) + 1 / n else 0

/-- Pointwise bound by consecutive differences of the harmonic sequence. -/
theorem abs_logCorrection_le {n : ℕ} (hn : 1 < n) :
    |logCorrection n| ≤ ((n : ℝ) - 1)⁻¹ - (n : ℝ)⁻¹ := by
  have h1 : 1 < (n : ℝ) := by exact_mod_cast hn
  have hnat : 0 < (n : ℝ) := by linarith
  have h : 0 < 1 - 1 / (n : ℝ) := sub_pos.mpr (div_lt_self zero_lt_one h1)
  unfold logCorrection
  split
  · rw [abs_of_nonpos (by linarith [log_le_sub_one_of_pos h])]
    calc
      _ ≤ (1 - 1 / (n : ℝ))⁻¹ - 1 - 1 / n := by linarith [one_sub_inv_le_log_of_pos h]
      _ = _ := by field_simp; ring
  rw [abs_zero]
  rw [← one_div, ← one_div]
  exact sub_nonneg.mpr (one_div_le_one_div_of_le
    (show 0 < (n : ℝ) - 1 by linarith) (sub_le_self _ zero_le_one))

theorem summable_logCorrection : Summable logCorrection := by
  apply Summable.of_abs
  refine ((summable_one_div_nat_pow.mpr one_lt_two).const_div
    2).of_nonneg_of_le (fun n ↦ abs_nonneg _) fun n ↦ ?_
  by_cases hn : 1 < n
  · refine (abs_logCorrection_le hn).trans ?_
    have h : 2 ≤ (n : ℝ) := by exact_mod_cast hn
    have hn' : 0 < (n : ℝ) - 1 := by linarith
    have hn'' : 0 < (n : ℝ) := by linarith
    field_simp
    linarith
  simp only [logCorrection, ite_eq_right (show ¬n.Prime from fun h ↦ hn h.one_lt), abs_zero]
  positivity

theorem logCorrection_tail_le {m : ℕ} (hm : 0 < m) :
    |∑ n ∈ Ioc 0 m, logCorrection n - (meisselMertensConstant - eulerMascheroniConstant)| ≤
      (m : ℝ)⁻¹ := by
  have hsum : ∑' n, logCorrection n = meisselMertensConstant - eulerMascheroniConstant := by
    rw [meisselMertensConstant_eq_eulerMascheroni_add_tsum, add_sub_cancel_left]
    rfl
  let S := fun k ↦ ∑ n ∈ Ioc 0 k, logCorrection n
  have hlim : Tendsto S atTop (𝓝 (meisselMertensConstant - eulerMascheroniConstant)) := by
    rw [← hsum]
    refine ((tendsto_add_atTop_iff_nat 1).mpr
      summable_logCorrection.hasSum.tendsto_sum_nat).congr' ?_
    filter_upwards with n
    rw [Nat.range_succ_eq_Icc_zero, ← add_sum_Ioc_eq_sum_Icc n.zero_le]
    simp [S, logCorrection]
  apply le_of_tendsto ((hlim.const_sub (S m)).abs)
  filter_upwards [eventually_ge_atTop m] with n hn
  suffices |S m - S n| ≤ (m : ℝ)⁻¹ - (n : ℝ)⁻¹ by
    exact this.trans (sub_le_self _ (by positivity))
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h := abs_logCorrection_le (show 1 < n + 1 by omega)
    push_cast at h ⊢
    rw [add_sub_cancel_right] at h
    rw [show S (n + 1) = S n + logCorrection (n + 1) from
      sum_Ioc_succ_top (Nat.zero_le n) logCorrection, ← sub_sub]
    exact (abs_sub _ _).trans (by linarith)

noncomputable def E₃ (x : ℝ) :=
  ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, log (1 - (1 : ℝ) / p) + log (log x) + eulerMascheroniConstant

theorem prod_one_minus_div_prime_eq {x : ℝ} (hx : 1 < x) :
    ∏ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 - (1 : ℝ) / p) =
      exp (-eulerMascheroniConstant) * exp (E₃ x) / log x := by
  have hlog : 0 < log x := log_pos hx
  have hpos : ∀ {p : ℕ}, p.Prime → (0 : ℝ) < 1 - 1 / p := fun {p} hp ↦ by
    have : (2 : ℝ) ≤ p := mod_cast hp.two_le
    grind [one_div_le_one_div_of_le two_pos this]
  rw [E₃, exp_add, exp_add, exp_sum, exp_log hlog, exp_neg,
    prod_congr rfl fun p hp ↦ exp_log (hpos (mem_filter.mp hp).2)]
  field_simp

theorem E₃.abs_le_explicit {x : ℝ} (hx : 2 ≤ x) :
    |E₃ x| ≤ (1 + (log 4 + 6 + E₁)) / log x := by
  have hl : 0 < log x := log_pos (by linarith)
  have hlog : log x ≤ (⌊x⌋₊ : ℝ) :=
    (log_le_sub_one_of_pos (by linarith : 0 < x)).trans (by linarith [Nat.lt_floor_add_one x])
  have hsum := logCorrection_tail_le (show 0 < ⌊x⌋₊ by exact_mod_cast hl.trans_le hlog)
  calc
    _ = |(∑ n ∈ Ioc 0 ⌊x⌋₊, logCorrection n -
        (meisselMertensConstant - eulerMascheroniConstant)) - E₂p x| := by
      unfold E₃ E₂p logCorrection
      rw [← sum_filter, sum_add_distrib]
      ring_nf
    _ ≤ _ := by
      rw [add_div, one_div]
      exact (abs_sub _ _).trans (add_le_add
        (hsum.trans (inv_anti₀ hl hlog)) (E₂p.eq_and_bound hx).2)

theorem E₃.isBigO : E₃ =O[atTop] fun x ↦ 1 / log x :=
  error_isBigO (fun _ hx ↦ E₃.abs_le_explicit hx)

theorem E₃.tendsto_zero : Tendsto E₃ atTop (𝓝 0) :=
  (isLittleO_one_iff ℝ).mp (E₃.isBigO.trans_isLittleO
    (by simpa only [one_div] using inv_log_isLittleO_one))

theorem prod_one_sub_inv_prime_isEquivalent :
    (fun x : ℝ ↦ ∏ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 - (1 : ℝ) / p)) ~[atTop]
      (fun x ↦ exp (-eulerMascheroniConstant) / log x) := by
  rw [isEquivalent_iff_tendsto_one]
  · refine (show Tendsto (fun x ↦ exp (E₃ x)) atTop (𝓝 1) by
      simpa using E₃.tendsto_zero.rexp).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have := log_pos hx
    rw [Pi.div_apply, prod_one_minus_div_prime_eq hx]
    field
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact div_ne_zero (exp_ne_zero _) (log_pos hx).ne'

theorem prod_one_sub_inv_prime_sub_main_isBigO :
    (fun x : ℝ ↦ ∏ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 - (1 : ℝ) / p) -
      exp (-eulerMascheroniConstant) / log x) =O[atTop] fun x ↦ 1 / (log x) ^ 2 := by
  have he : (fun x ↦ exp (E₃ x) - 1) =O[atTop] E₃ := by
    simpa [Function.comp_def] using
      (differentiableAt_exp (x := 0)).isBigO_sub.comp_tendsto E₃.tendsto_zero
  have hi := (isBigO_refl (fun x ↦ 1 / log x) atTop).const_mul_left
    (exp (-eulerMascheroniConstant))
  refine (hi.mul (he.trans E₃.isBigO)).congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    rw [prod_one_minus_div_prime_eq hx]
    ring
  filter_upwards with x
  ring

end Mertens

open Filter Asymptotics Real Finset

theorem Nat.totient_primorial_div_isEquivalent :
    (fun x : ℝ ↦ ((primorial ⌊x⌋₊).totient : ℝ) / primorial ⌊x⌋₊) ~[atTop]
      fun x ↦ exp (-eulerMascheroniConstant) / Real.log x := by
  refine Mertens.prod_one_sub_inv_prime_isEquivalent.congr_left (Eventually.of_forall fun x ↦ ?_)
  let n := ⌊x⌋₊
  have h := congrArg (fun y : ℚ ↦ (y : ℝ)) (Nat.totient_eq_mul_prod_factors (primorial n))
  have hn : (primorial n : ℝ) ≠ 0 := by exact_mod_cast (primorial_pos n).ne'
  simp only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub,
    Rat.cast_one, Rat.cast_inv, primeFactors_primorial, primesLE_eq_filter_Ioc_zero] at h
  dsimp only
  dsimp only [n] at h hn
  rw [h, mul_div_cancel_left₀ _ hn]
  simp only [one_div]

theorem Nat.tendsto_totient_primorial_div :
    Tendsto (fun n : ℕ ↦ ((primorial n).totient : ℝ) / primorial n) atTop (nhds 0) := by
  have hs := Nat.totient_primorial_div_isEquivalent.symm.tendsto_nhds
    (tendsto_const_nhds.div_atTop tendsto_log_atTop)
  simpa only [Function.comp_def, Nat.floor_natCast] using hs.comp tendsto_natCast_atTop_atTop

theorem Nat.exists_totient_div_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, n ≠ 0 ∧ (n.totient : ℝ) / n < ε := by
  obtain ⟨m,hm⟩ := (tendsto_totient_primorial_div.eventually (gt_mem_nhds hε)).exists
  exact ⟨_, (primorial_pos m).ne', hm⟩

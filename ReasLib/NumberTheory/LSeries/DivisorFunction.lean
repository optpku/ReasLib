/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.NumberTheory.LSeries.EulerFactor
public import ReasLib.NumberTheory.LSeries.PowerDivisors
public import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Dirichlet series of divisor functions

The squarefree indicator, `2 ^ ω n`, `τ (n ^ 2)` and `τ n ^ 2` are successive
divisor sums. Each step multiplies the Dirichlet series by `ζ(s)` and proves
absolute convergence at the same time.
-/

@[expose] public section

open ArithmeticFunction hiding log
open Nat Finset Real
open scoped ArithmeticFunction.zeta ArithmeticFunction.sigma
  ArithmeticFunction.Moebius ArithmeticFunction.omega LSeries.notation

/-- Divisor summation on coefficients multiplies the generating series by zeta. -/
theorem LSeriesHasSum.divisorSum {f : ℕ → ℂ} {s a : ℂ}
    (h : LSeriesHasSum f s a) (hs : 1 < s.re) :
    LSeriesHasSum (fun n ↦ ∑ d ∈ n.divisors, f d) s (a * riemannZeta s) := by
  rw [← LSeries.convolution_one]
  exact h.convolution (LSeriesHasSum_one hs)

namespace ArithmeticFunction

/-- The `k`-fold divisor function generates the `k`-th power of zeta. -/
theorem LSeriesHasSum_divisorFunction (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum ↗(divisorFunction k) s (riemannZeta s ^ k) := by
  change LSeriesHasSum ↗(divisorFunction k : ArithmeticFunction ℂ) s _
  induction k with
  | zero =>
    rw [divisorFunction, pow_zero, natCoe_one, one_eq_delta, pow_zero, LSeriesHasSum_iff]
    exact ⟨(hasSum_single 1 fun n hn ↦ by simp [LSeries.term_delta, hn]).summable,
      congr_fun LSeries_delta s⟩
  | succ k ih =>
    rw [divisorFunction, pow_succ, natCoe_mul, pow_succ]
    exact LSeriesHasSum_mul ih (LSeriesHasSum_zeta hs)

theorem LSeriesHasSum_two_pow_omega {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n ↦ 2 ^ ω n) s (riemannZeta s ^ 2 / riemannZeta (2 * s)) := by
  have h := (LSeriesHasSum_moebius_sq hs).divisorSum hs
  rw [div_mul_eq_mul_div, ← sq] at h
  refine (LSeriesHasSum_congr _ _ (fun {n} hn ↦ ?_)).mp h
  exact_mod_cast sum_moebius_sq hn

theorem LSeriesHasSum_tauOnSquares {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n ↦ τ (n ^ 2)) s (riemannZeta s ^ 3 / riemannZeta (2 * s)) := by
  have h := (LSeriesHasSum_two_pow_omega hs).divisorSum hs
  rw [div_mul_eq_mul_div, ← pow_succ] at h
  refine (LSeriesHasSum_congr _ _ (fun {n} _ ↦ ?_)).mp h
  exact_mod_cast sum_two_pow_omega n

theorem LSeriesHasSum_tau_sq {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n ↦ (τ n) ^ 2) s (riemannZeta s ^ 4 / riemannZeta (2 * s)) := by
  have h := (LSeriesHasSum_tauOnSquares hs).divisorSum hs
  rw [div_mul_eq_mul_div, ← pow_succ] at h
  refine (LSeriesHasSum_congr _ _ (fun {n} _ ↦ ?_)).mp h
  exact_mod_cast sum_tauOnSquares n

private theorem double_re_gt_one {s : ℂ} (hs : 1 < s.re) : 1 < (2 * s).re := by
  norm_num [Complex.mul_re]
  linarith

theorem zeta_alt (s : ℂ) (hs : 1 < s.re) :
    riemannZeta s = riemannZeta (2 * s) * LSeries (fun n ↦ (μ n : ℂ) ^ 2) s := by
  rw [(LSeriesHasSum_moebius_sq hs).LSeries_eq, mul_div_cancel₀ _
    (riemannZeta_ne_zero_of_one_lt_re (double_re_gt_one hs))]

theorem zeta_pow_two (s : ℂ) (hs : 1 < s.re) :
    riemannZeta s ^ 2 = riemannZeta (2 * s) * LSeries (fun n ↦ 2 ^ ω n) s := by
  rw [(LSeriesHasSum_two_pow_omega hs).LSeries_eq, mul_div_cancel₀ _
    (riemannZeta_ne_zero_of_one_lt_re (double_re_gt_one hs))]

theorem zeta_pow_three_eq (s : ℂ) (hs : 1 < s.re) :
    riemannZeta s ^ 3 = riemannZeta (2 * s) * LSeries (fun n ↦ τ (n ^ 2)) s := by
  rw [(LSeriesHasSum_tauOnSquares hs).LSeries_eq, mul_div_cancel₀ _
    (riemannZeta_ne_zero_of_one_lt_re (double_re_gt_one hs))]

theorem zeta_pow_four_eq (s : ℂ) (hs : 1 < s.re) :
    riemannZeta s ^ 4 = riemannZeta (2 * s) * LSeries (fun n ↦ (τ n) ^ 2) s := by
  rw [(LSeriesHasSum_tau_sq hs).LSeries_eq, mul_div_cancel₀ _
    (riemannZeta_ne_zero_of_one_lt_re (double_re_gt_one hs))]

theorem zeta_mul_tau_square_eq (s : ℂ) (hs : 1 < s.re) :
    riemannZeta s * LSeries (fun n ↦ τ (n ^ 2)) s =
      LSeries (fun n ↦ (τ n) ^ 2) s := by
  rw [(LSeriesHasSum_tauOnSquares hs).LSeries_eq, (LSeriesHasSum_tau_sq hs).LSeries_eq,
    ← mul_div_assoc, mul_comm _ (_ ^ 3), ← pow_succ]

theorem zeta_pow_three_eq_alt (s : ℂ) (hs : 1 < s.re) :
    riemannZeta s ^ 3 =
      LSeries (fun n ↦ ∑ dm ∈ n.divisors ×ˢ n.divisors with dm.1 ^ 2 * dm.2 = n,
        τ (dm.2 ^ 2)) s := by
  have hz := LSeriesHasSum_zeta (double_re_gt_one hs)
  have ht := (LSeriesHasSum_tauOnSquares hs).LSeriesSummable.LSeriesHasSum
  have h := LSeriesHasSum.powDivisorConvolution (Nat.castRingHom ℂ) (f := ζ) (g := tauOnSquares)
    (by decide : (2 : ℕ) ≠ 0) (s := s) (a := riemannZeta (2 * s))
    (by simpa only [Nat.cast_ofNat, Nat.coe_castRingHom] using hz) ht
  rw [zeta_pow_three_eq s hs, ← h.LSeries_eq]
  refine LSeries_congr (fun {n} hn ↦ ?_) s
  rw [powDivisorConvolution_apply, map_sum, Nat.sum_divisors_filter_pow_dvd n 2
    (fun d m ↦ (Nat.castRingHom ℂ) (ζ d * tauOnSquares m))]
  refine sum_congr rfl fun p hp ↦ ?_
  have hp' := (mem_product.mp (mem_filter.mp hp).1).1
  rw [zeta_apply_ne (pos_of_mem_divisors hp').ne', one_mul]
  rfl

noncomputable def sigmaR {R : Type*} [Semiring R] [HPow R R R] (s : R) : ArithmeticFunction R where
  toFun := fun n ↦ ∑ d ∈ n.divisors, (d : R) ^ s
  map_zero' := by simp

scoped[ArithmeticFunction] notation "σᴿ" => ArithmeticFunction.sigmaR

lemma sigmaR_natCast (k n : ℕ) :
    σᴿ k n = σ k n := by
  unfold sigmaR sigma
  simp only [cast_id, coe_mk]

lemma sigmaR_apply {n : ℕ} {s : ℂ} : σᴿ s n = ∑ d ∈ divisors n, (d : ℂ) ^ s := by
  rfl

lemma sigmaR_complex_natCast (k n : ℕ) :
    σᴿ (k : ℂ) n = σᴿ k n := by
  simp only [sigmaR_apply, Complex.cpow_natCast, sigmaR_natCast, sigma_apply, cast_sum, cast_pow]

lemma sigmaR_apply_prime_pow {p i : ℕ} {s : ℂ} (hp : p.Prime) :
    σᴿ s (p ^ i) = ∑ j ∈ .range (i + 1), (p : ℂ) ^ (j * s) := by
  simp only [sigmaR_apply, divisors_prime_pow hp, sum_map, Function.Embedding.coeFn_mk, cast_pow]
  congr 1
  funext x
  exact Eq.symm (Complex.natCast_cpow_natCast_mul p x s)

lemma sigmaR_one_apply (n : ℕ) : σᴿ (1 : ℂ) n = ∑ d ∈ divisors n, d := by
  simp only [sigmaR_apply, Complex.cpow_one, cast_sum]

lemma sigmaR_one_apply_prime_pow {p i : ℕ} (hp : p.Prime) :
    σᴿ (1 : ℂ) (p ^ i) = ∑ k ∈ .range (i + 1), p ^ k := by
  simp only [sigmaR_apply_prime_pow hp, mul_one, Complex.cpow_natCast, cast_sum, cast_pow]

lemma sigmaR_eq_sum_div {n : ℕ} {s : ℂ} :
    σᴿ s n = ∑ d ∈ divisors n, ((n / d) : ℂ) ^ s := by
  rw [sigmaR_apply, ← sum_div_divisors]
  refine Finset.sum_congr rfl ?_
  intro d hd
  rw [Nat.cast_div (dvd_of_mem_divisors hd) (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne')]

lemma sigmaR_zero_apply (n : ℕ) :
    σᴿ (0 : ℂ) n = #n.divisors := by
  simp only [sigmaR_apply, Complex.cpow_zero, sum_const, nsmul_eq_mul, mul_one]

lemma sigmaR_zero_apply_prime_pow {p i : ℕ} (hp : p.Prime) :
    σᴿ (0 : ℂ) (p ^ i) = i + 1 := by
  simp only [sigmaR_apply_prime_pow hp, mul_zero, Complex.cpow_zero, sum_const, card_range,
    nsmul_eq_mul, cast_add, cast_one, mul_one]

lemma sigmaR_one (s : ℂ) :
    σᴿ s 1 = 1 := by
  simp only [sigmaR_apply, divisors_one, sum_singleton, cast_one, Complex.one_cpow]

theorem sigmaR_eq_zeta_mul_powR (ν : ℂ) :
    sigmaR ν = (zeta : ArithmeticFunction ℂ) * powR ν := by
  ext n
  rw [sigmaR_apply, coe_zeta_mul_apply]
  exact sum_congr rfl fun _ hd ↦ (powR_apply (Nat.pos_of_mem_divisors hd).ne' ν).symm

theorem isMultiplicative_sigmaR {s : ℂ} : IsMultiplicative (σᴿ s) := by
  rw [sigmaR_eq_zeta_mul_powR]
  exact isMultiplicative_zeta.natCast.mul isMultiplicative_powR

theorem sigmaR_eq_prod_primeFactors {n : ℕ} {s : ℂ} (hn : n ≠ 0) :
    σᴿ s n = ∏ p ∈ n.primeFactors, ∑ i ∈ range (n.factorization p + 1), (p : ℂ) ^ (i * s) := by
  rw [isMultiplicative_sigmaR.multiplicative_factorization _ hn]
  exact prod_congr n.support_factorization fun _ h ↦
    sigmaR_apply_prime_pow <| prime_of_mem_primeFactors h

end ArithmeticFunction

/-- The effect of multiplying coefficients by a power is translation in `s`.
The coefficient at zero is immaterial, including when the exponent is zero. -/
theorem LSeries.term_mul_cpow (f : ℕ → ℂ) (ν s : ℂ) :
    LSeries.term (fun n ↦ f n * (n : ℂ) ^ ν) s = LSeries.term f (s - ν) := by
  funext n
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr hn)]
  simp [div_eq_mul_inv, mul_assoc]

namespace ArithmeticFunction

theorem term_powR (ν s : ℂ) :
    LSeries.term (powR ν) s = LSeries.term 1 (s - ν) := by
  rw [← LSeries.term_mul_cpow]
  exact funext (LSeries.term_congr (fun {n} hn ↦ by simp [powR_apply hn]) s)

theorem LSeriesHasSum_powR (ν : ℂ) {s : ℂ} (hs : 1 < (s - ν).re) :
    LSeriesHasSum (powR ν) s (riemannZeta (s - ν)) := by
  rw [LSeriesHasSum, term_powR]
  exact LSeriesHasSum_one hs

theorem LSeriesSummable_powR_iff (ν s : ℂ) :
    LSeriesSummable (powR ν) s ↔ ν.re + 1 < s.re := by
  rw [LSeriesSummable, term_powR, ← LSeriesSummable, LSeriesSummable_one_iff, Complex.sub_re]
  constructor <;> intro h <;> linarith

theorem abscissa_powR (ν : ℂ) :
    LSeries.abscissaOfAbsConv (powR ν) = ↑(ν.re + 1) := by
  apply le_antisymm
  · exact LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun _ hy ↦ (LSeriesSummable_powR_iff _ _).mpr hy)
  · by_contra! h
    have hc := LSeriesSummable_of_abscissaOfAbsConv_lt_re
      (f := powR ν) (s := (ν.re + 1 : ℝ)) h
    exact lt_irrefl _ ((LSeriesSummable_powR_iff _ _).mp hc)

/-- Dirichlet series of the sum of the complex powers of the divisors. -/
theorem LSeriesHasSum_sigmaR (ν : ℂ) {s : ℂ} (hs : 1 < s.re) (hsν : 1 < (s - ν).re) :
    LSeriesHasSum (σᴿ ν) s (riemannZeta s * riemannZeta (s - ν)) := by
  rw [sigmaR_eq_zeta_mul_powR]
  exact LSeriesHasSum_mul (LSeriesHasSum_zeta hs) (LSeriesHasSum_powR ν hsν)

/-- Summing Euler's totient over divisors gives the identity function. -/
theorem LSeriesHasSum_totient {s : ℂ} (hs : 2 < s.re) :
    LSeriesHasSum (fun n ↦ (n.totient : ℂ)) s (riemannZeta (s - 1) / riemannZeta s) := by
  have hs₁ : 1 < s.re := by linarith
  have hs₂ : 1 < (s - 1).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have ht : LSeriesSummable (fun n ↦ (n.totient : ℂ)) s := by
    apply LSeriesSummable_of_le_const_mul_rpow (x := 2) hs
    refine ⟨1, fun n _ ↦ ?_⟩
    rw [one_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Complex.norm_natCast]
    exact_mod_cast Nat.totient_le n
  refine LSeriesHasSum_iff.mpr ⟨ht, (eq_div_iff (riemannZeta_ne_zero_of_one_lt_re hs₁)).mpr ?_⟩
  rw [← (ht.LSeriesHasSum.divisorSum hs₁).LSeries_eq, ← (LSeriesHasSum_powR 1 hs₂).LSeries_eq]
  exact LSeries_congr (fun {n} hn ↦ by rw [← Nat.cast_sum, Nat.sum_totient,
    powR_apply hn, Complex.cpow_one]) s

end ArithmeticFunction

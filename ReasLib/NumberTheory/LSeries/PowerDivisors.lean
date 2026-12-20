/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.NumberTheory.ArithmeticFunction.PowerDivisors
public import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Dirichlet series of sums over power divisors

Reindexing along `d ↦ d ^ k` changes the parameter from `s` to `k * s`.
The usual product formula then applies without a second convergence argument.
-/

@[expose] public section

open ArithmeticFunction Nat Finset Function
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta LSeries.notation

namespace LSeriesHasSum

variable {k : ℕ} {s a b : ℂ}

/-- Transport a convergent Dirichlet series to the subsequence of perfect `k`th powers. -/
theorem extend_pow {f : ℕ → ℂ} (hf : LSeriesHasSum f (k * s) a) (hk : k ≠ 0) :
    LSeriesHasSum (extend (fun d : ℕ ↦ d ^ k) f 0) s a := by
  have hinj := Nat.pow_left_injective hk
  let g := extend (fun d : ℕ ↦ d ^ k) f 0
  have hsupp : ∀ n ∉ Set.range (fun d : ℕ ↦ d ^ k), LSeries.term g s n = 0 := by
    intro n hn
    have hz : g n = 0 := extend_apply' (f := fun d : ℕ ↦ d ^ k) f (0 : ℕ → ℂ) n hn
    simp [LSeries.term, hz]
  apply (hinj.hasSum_iff hsupp).mp
  have he : LSeries.term g s ∘ (fun d : ℕ ↦ d ^ k) = LSeries.term f (k * s) := by
    funext d
    by_cases hd : d = 0
    · simp [hd, hk]
    rw [comp_apply, LSeries.term_of_ne_zero (pow_ne_zero _ hd),
      LSeries.term_of_ne_zero hd, Nat.cast_pow, Complex.natCast_cpow_natCast_mul,
      show g (d ^ k) = f d from hinj.extend_apply f 0 d]
  rwa [he]

/-- The coefficient of `n` in the product is a sum over `d^k * m = n`.
The coefficient ring may be integral even though the series is complex. -/
theorem powDivisorConvolution {R : Type*} [CommSemiring R] (coeff : R →+* ℂ)
    {f g : ArithmeticFunction R} (hk : k ≠ 0)
    (hf : LSeriesHasSum (fun n ↦ coeff (f n)) (k * s) a)
    (hg : LSeriesHasSum (fun n ↦ coeff (g n)) s b) :
    LSeriesHasSum (fun n ↦ coeff (powDivisorConvolution k f g n)) s (a * b) := by
  classical
  convert (hf.extend_pow hk).convolution hg using 1
  funext n
  rw [powDivisorConvolution_apply, map_sum, LSeries.convolution_def]
  let F := extend (fun d : ℕ ↦ d ^ k) (fun n ↦ coeff (f n)) 0
  change _ = ∑ p ∈ n.divisorsAntidiagonal, F p.1 * coeff (g p.2)
  rw [Nat.sum_divisorsAntidiagonal (fun d m ↦ F d * coeff (g m))]
  rw [← sum_filter_of_ne (f := fun d ↦ F d * coeff (g (n / d))) (p := fun d ↦ d ∈ Set.range (fun t : ℕ ↦ t ^ k))]
  · refine sum_bij (fun d _ ↦ d ^ k) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hd, hk'⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨mem_divisors.mpr ⟨hk', (mem_divisors.mp hd).2⟩, d, rfl⟩
    · exact fun _ _ _ _ h ↦ Nat.pow_left_injective hk h
    · intro d hd
      obtain ⟨hd, t, rfl⟩ := mem_filter.mp hd
      obtain ⟨ht, hn⟩ := mem_divisors.mp hd
      exact ⟨t, mem_filter.mpr ⟨mem_divisors.mpr ⟨Nat.dvd_of_pow_dvd (Nat.pos_of_ne_zero hk) ht, hn⟩,
        ht⟩, rfl⟩
    · intro d _
      rw [map_mul]
      exact congrArg (· * coeff (g (n / d ^ k))) ((Nat.pow_left_injective hk).extend_apply
        (fun t ↦ coeff (f t)) 0 d).symm
  · intro d hd h
    by_contra h'
    have hz : F d = 0 := extend_apply' (f := fun t : ℕ ↦ t ^ k) (fun t ↦ coeff (f t)) (0 : ℕ → ℂ) d h'
    simp [hz] at h

end LSeriesHasSum

namespace ArithmeticFunction

/-- Möbius inversion for the Dirichlet series, including absolute convergence. -/
theorem LSeriesHasSum_moebius {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n ↦ (μ n : ℂ)) s (riemannZeta s)⁻¹ := by
  have hc := LSeries_zeta_mul_Lseries_moebius hs
  rw [LSeries_zeta_eq_riemannZeta hs] at hc
  rw [inv_eq_of_mul_eq_one_right hc]
  exact (LSeriesSummable_moebius_iff.mpr hs).LSeriesHasSum

/-- Real specialization of the Möbius series on the half-line of absolute convergence. -/
theorem hasSum_moebius_div_rpow {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ ↦ (μ n : ℝ) / (n : ℝ) ^ s) (riemannZeta s).re⁻¹ := by
  rw [← Complex.hasSum_ofReal, Complex.ofReal_inv,
    show ((riemannZeta s).re : ℂ) = riemannZeta s by
      simp [Complex.ext_iff, riemannZeta_im_eq_zero_of_one_lt hs]]
  refine HasSum.congr_fun (LSeriesHasSum_moebius (s := s) hs) (fun n ↦ ?_)
  have hs₀ : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hs).ne'
  rw [LSeries.term_of_ne_zero' hs₀, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg _)]
  simp

private theorem zeta_int_hasSum {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n ↦ Int.castRingHom ℂ ((ζ : ArithmeticFunction ℤ) n)) s
      (riemannZeta s) := by
  simpa only [natCoe_apply, Int.coe_castRingHom, Int.cast_natCast] using LSeriesHasSum_zeta hs

private theorem one_lt_re_double {s : ℂ} (hs : 1 < s.re) : 1 < ((↑(2 : ℕ) : ℂ) * s).re := by
  norm_num [Complex.mul_re]
  linarith

/-- The Dirichlet series of the squarefree indicator. -/
theorem LSeriesHasSum_moebius_sq {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n ↦ (μ n : ℂ) ^ 2) s (riemannZeta s / riemannZeta (2 * s)) := by
  have h := LSeriesHasSum.powDivisorConvolution (Int.castRingHom ℂ)
    (f := μ) (g := (ζ : ArithmeticFunction ℤ)) (by decide : (2 : ℕ) ≠ 0)
    (LSeriesHasSum_moebius (one_lt_re_double hs)) (zeta_int_hasSum hs)
  rw [← moebius_ppow_two_eq_powDivisorConvolution, mul_comm] at h
  simpa only [Int.coe_castRingHom, ppow_apply (show 0 < 2 by decide), Int.cast_pow,
    Nat.cast_ofNat, div_eq_mul_inv] using h

/-- The Dirichlet series of the Liouville function reverses the two factors. -/
theorem LSeriesHasSum_liouville {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n ↦ (liouville n : ℂ)) s (riemannZeta (2 * s) / riemannZeta s) := by
  have h := LSeriesHasSum.powDivisorConvolution (Int.castRingHom ℂ)
    (f := (ζ : ArithmeticFunction ℤ)) (g := μ) (by decide : (2 : ℕ) ≠ 0)
    (zeta_int_hasSum (one_lt_re_double hs)) (LSeriesHasSum_moebius hs)
  simpa only [← liouville_eq_powDivisorConvolution, Int.coe_castRingHom,
    Nat.cast_ofNat, div_eq_mul_inv] using h

end ArithmeticFunction

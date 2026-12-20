/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import ReasLib.NumberTheory.LSeries.EulerFactor
public import ReasLib.NumberTheory.LSeries.PowerDivisors
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Field
public import ReasLib.Topology.Algebra.InfiniteSum.Comparison
public import ReasLib.NumberTheory.LSeries.Nonnegative

/-!
# Euler products and lower bounds for zeta

The completely multiplicative Liouville function has Dirichlet series
`ζ(2s) / ζ(s)`. Its factors at a real argument `σ` give a uniform lower
bound for the absolute value of zeta on the line `σ + it`.
-/

@[expose] public section

open scoped BigOperators Topology
open Complex Filter Real Set

/-- The point `σ + it` on the vertical line with real part `σ`. -/
def verticalLine (σ t : ℝ) : ℂ := σ + t * Complex.I

lemma verticalLine_re (σ t : ℝ) : (verticalLine σ t).re = σ := by
  simp [verticalLine]

lemma verticalLine_im (σ t : ℝ) : (verticalLine σ t).im = t := by
  simp [verticalLine]

lemma verticalLine_add_const (s : ℂ) (h t : ℝ) :
    s + (h : ℂ) + t * Complex.I = verticalLine (s.re + h) (s.im + t) := by
  apply Complex.ext <;> simp [verticalLine, add_assoc, add_comm]

namespace Nat.Primes

/-- `‖p^{-s}‖ = p^{- re s}` for a prime `p`. -/
lemma norm_cpow_neg_eq_rpow_neg_re (p : Nat.Primes) (s : ℂ) :
    ‖((p : ℕ) : ℂ) ^ (-s)‖ = ((p : ℕ) : ℝ) ^ (-s.re) := by
  have hx : 0 < ((p : ℕ) : ℝ) := Nat.cast_pos.mpr p.property.pos
  simpa [Complex.ofReal_natCast, Complex.neg_re] using
    Complex.norm_cpow_eq_rpow_re_of_pos hx (-s)

lemma norm_cpow_neg_lt_one (p : Nat.Primes) (s : ℂ) (hs : 0 < s.re) :
    ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_cpow_neg_eq_rpow_neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.property.one_lt)
    (neg_lt_zero.mpr hs)

lemma one_sub_cpow_neg_ne_zero (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    1 - ((p : ℕ) : ℂ) ^ (-s) ≠ 0 := by
  intro h
  simpa [(sub_eq_zero.mp h).symm] using norm_cpow_neg_lt_one p s hs

/-- `(p : ℝ)^(-r)` coerces to `(p : ℂ)^(-r)` for a prime `p` and real exponent `r`. -/
lemma cpow_neg_ofReal (p : Nat.Primes) (r : ℝ) :
    (((((p : ℕ) : ℝ) ^ (-r)) : ℝ) : ℂ) = ((p : ℕ) : ℂ) ^ (-((r : ℝ) : ℂ)) := by
  have hp : 0 ≤ ((p : ℕ) : ℝ) := by positivity
  simpa using Complex.ofReal_cpow (x := ((p : ℕ) : ℝ)) (hx := hp) (y := -r)

/-- `(1 + p^{-r})⁻¹` in `ℂ` equals the real inverse cast from `ℝ`. -/
lemma cast_inv_one_add (p : Nat.Primes) (r : ℝ) :
    ((1 + ((p : ℕ) : ℂ) ^ (-((r : ℝ) : ℂ)))⁻¹) =
      (((1 + ((p : ℕ) : ℝ) ^ (-r))⁻¹ : ℝ) : ℂ) := by
  calc
    ((1 + ((p : ℕ) : ℂ) ^ (-((r : ℝ) : ℂ)))⁻¹)
        = ((1 + (((((p : ℕ) : ℝ) ^ (-r)) : ℝ) : ℂ))⁻¹) := by rw [← cpow_neg_ofReal p r]
    _ = (((1 + ((p : ℕ) : ℝ) ^ (-r))⁻¹ : ℝ) : ℂ) := by
      simp [Complex.ofReal_add, Complex.ofReal_inv, Complex.ofReal_one]

lemma norm_cast_inv_one_add (p : Nat.Primes) (r : ℝ) :
    ‖((1 + ((p : ℕ) : ℂ) ^ (-((r : ℝ) : ℂ)))⁻¹)‖ = (1 + ((p : ℕ) : ℝ) ^ (-r))⁻¹ := by
  have hden : 0 ≤ 1 + ((p : ℕ) : ℝ) ^ (-r) := by positivity
  rw [cast_inv_one_add, Complex.norm_real]
  exact Real.norm_of_nonneg (inv_nonneg.mpr hden)

/-- Compare inverse Euler factors at equal real parts. -/
lemma inv_one_add_rpow_le (p : Nat.Primes) (σ t : ℝ) (hσ : 0 < σ) :
    (1 + ((p : ℕ) : ℝ) ^ (-σ))⁻¹ ≤
      ‖(1 - ((p : ℕ) : ℂ) ^ (-verticalLine σ t))⁻¹‖ := by
  rw [norm_inv]
  apply (inv_le_inv₀ (by positivity)
    (norm_pos_iff.mpr (p.one_sub_cpow_neg_ne_zero (by rwa [verticalLine_re])))).mpr
  simpa only [norm_one, norm_cpow_neg_eq_rpow_neg_re, verticalLine_re] using
    norm_sub_le (1 : ℂ) (((p : ℕ) : ℂ) ^ (-verticalLine σ t))

/-- The ratio of the Euler factors at `2s` and `s`. -/
lemma eulerFactor_ratio (p : Nat.Primes) (s : ℂ) (hs : 0 < s.re) :
    (1 + ((p : ℕ) : ℂ) ^ (-s))⁻¹ =
      (1 - ((p : ℕ) : ℂ) ^ (-(2 * s)))⁻¹ / (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹ := by
  have hpow : ((p : ℕ) : ℂ) ^ (-(2 * s)) = (((p : ℕ) : ℂ) ^ (-s)) ^ 2 := by
    rw [show -(2 * s) = ((2 : ℕ) : ℂ) * (-s) by push_cast; ring, cpow_nat_mul]
  rw [hpow, show ∀ z : ℂ, 1 - z ^ 2 = (1 + z) * (1 - z) from fun z ↦ by ring,
    mul_inv, mul_div_cancel_right₀ _ (inv_ne_zero (p.one_sub_cpow_neg_ne_zero hs))]

end Nat.Primes

/-- The Euler product of `ζ(2s) / ζ(s)` on the whole half-plane of absolute convergence. -/
theorem riemannZeta_ratio_hasProd (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (1 + ((p : ℕ) : ℂ) ^ (-s))⁻¹)
      (riemannZeta (2 * s) / riemannZeta s) := by
  have h : LSeriesHasSum (ArithmeticFunction.liouville : ArithmeticFunction ℂ) s
      (riemannZeta (2 * s) / riemannZeta s) := ArithmeticFunction.LSeriesHasSum_liouville hs
  have h₀ : s ≠ 0 := by rintro rfl; norm_num at hs
  refine (h.eulerProduct_complete ArithmeticFunction.isCompletelyMultiplicative_liouville h₀).congr_fun ?_
  intro p
  simp [ArithmeticFunction.intCoe_apply, ArithmeticFunction.liouville_apply p.prop.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime p.prop]

theorem riemannZeta_div_riemannZeta_eq_tprod_inv_one_add (s : ℂ) (hs : 1 < s.re) :
    riemannZeta (2 * s) / riemannZeta s =
      ∏' p : Nat.Primes, (1 + ((p : ℕ) : ℂ) ^ (-s))⁻¹ :=
  (riemannZeta_ratio_hasProd s hs).tprod_eq.symm

theorem norm_riemannZeta_eulerProduct (s : ℂ) (hs : 1 < s.re) :
    ‖riemannZeta s‖ = ∏' p : Nat.Primes, (‖1 - ((p : ℕ) : ℂ) ^ (-s)‖)⁻¹ := by
  simpa only [norm_inv] using (riemannZeta_eulerProduct_hasProd hs).norm.tprod_eq.symm

theorem riemannZeta_norm_ratio_hasProd (σ : ℝ) (hσ : 1 < σ) :
    HasProd (fun p : Nat.Primes ↦ (1 + ((p : ℕ) : ℝ) ^ (-σ))⁻¹)
      ‖riemannZeta (2 * (σ : ℂ)) / riemannZeta σ‖ :=
  (riemannZeta_ratio_hasProd σ hσ).norm.congr_fun fun p ↦
    (p.norm_cast_inv_one_add σ).symm

/-- A uniform Euler-product lower bound on any vertical line to the right of 1. -/
theorem norm_riemannZeta_ratio_le_on_verticalLine (σ t : ℝ) (hσ : 1 < σ) :
    ‖riemannZeta (2 * (σ : ℂ)) / riemannZeta σ‖ ≤ ‖riemannZeta (verticalLine σ t)‖ := by
  have hs : 1 < (verticalLine σ t).re := by rwa [verticalLine_re]
  exact (riemannZeta_norm_ratio_hasProd σ hσ).le_of_nonneg
    (riemannZeta_eulerProduct_hasProd hs).norm (fun _ ↦ by positivity)
    fun p ↦ p.inv_one_add_rpow_le σ t (zero_lt_one.trans hσ)

theorem exists_pos_le_norm_riemannZeta_verticalLine (σ : ℝ) (hσ : 1 < σ) :
    ∃ a > 0, ∀ t : ℝ, a ≤ ‖riemannZeta (verticalLine σ t)‖ := by
  have h2 : 1 < (2 * (σ : ℂ)).re := by simp; linarith
  exact ⟨_, norm_pos_iff.mpr (div_ne_zero (riemannZeta_ne_zero_of_one_lt_re h2)
    (riemannZeta_ne_zero_of_one_lt_re (s := (σ : ℂ)) hσ)),
    fun t ↦ norm_riemannZeta_ratio_le_on_verticalLine σ t hσ⟩

/-- On `re s = 3/2` the absolute Euler product gives a lower bound independent of height. -/
theorem norm_riemannZeta_ratio_le_three_halves (t : ℝ) :
    ‖riemannZeta 3 / riemannZeta (3 / 2)‖₊ ≤ ‖riemannZeta (3 / 2 + Complex.I * t)‖₊ := by
  apply NNReal.coe_le_coe.mp
  rw [coe_nnnorm, coe_nnnorm]
  have h2 : (2 : ℂ) * ((3 / 2 : ℝ) : ℂ) = 3 := by norm_num
  have h := norm_riemannZeta_ratio_le_on_verticalLine (3 / 2) t (by norm_num)
  rw [h2] at h
  simpa [verticalLine, mul_comm] using h

open scoped ComplexOrder in
/-- The first term in the positive Dirichlet series. -/
theorem one_le_norm_riemannZeta {σ : ℝ} (hs : 1 < σ) : 1 ≤ ‖riemannZeta σ‖ := by
  have hn : 1 < (σ : ℂ).re := hs
  have ht : Summable (LSeries.term 1 (σ : ℂ)) := LSeriesSummable_one_iff.mpr hn
  rw [← LSeries_one_eq_riemannZeta hn, LSeries.norm_eq_tsum_norm_of_nonneg (a := 1)
    (fun _ ↦ zero_le_one) ht]
  simpa [LSeries.term] using ht.norm.le_tsum 1 (fun _ _ ↦ norm_nonneg _)

/-- The same real value bounds both ζ and its reciprocal on the entire
closed half-plane to the right of `σ > 1`. -/
theorem norm_inv_riemannZeta_le_of_le_re {σ : ℝ} {s : ℂ}
    (hσ : 1 < σ) (hs : σ ≤ s.re) : ‖(riemannZeta s)⁻¹‖ ≤ ‖riemannZeta σ‖ := by
  have h := hσ.trans_le hs
  have hh := norm_riemannZeta_ratio_le_on_verticalLine s.re s.im h
  rw [show verticalLine s.re s.im = s from Complex.re_add_im s, norm_div] at hh
  have hn : 1 ≤ ‖riemannZeta (2 * (s.re : ℂ))‖ := by
    simpa only [ofReal_mul, ofReal_ofNat] using
      one_le_norm_riemannZeta (σ := 2 * s.re) (by linarith)
  have hp := norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re h)
  have hr := norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (s := s.re) h)
  rw [norm_inv, ← one_div, div_le_iff₀ hp, mul_comm]
  exact (hn.trans ((div_le_iff₀ hr).mp hh)).trans
    (mul_le_mul_of_nonneg_left (norm_riemannZeta_le_of_le_re (s := s.re) hσ hs) hp.le)

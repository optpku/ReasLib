/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Order.Interval.Finset.SuccPred

/-!
# Complete multiplicativity and divisor sums

A completely multiplicative arithmetic function is a monoid homomorphism
preserving zero. Its divisor sum is multiplicative on coprime inputs. Applying
this to products of prime powers gives a finite Euler product for divisors
with prescribed prime support.
-/

@[expose] public section

open Nat Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

/-- Bundling complete multiplicativity introduces no extra condition at zero. -/
theorem ArithmeticFunction.exists_monoidWithZeroHom_iff {R : Type*} [MulZeroOneClass R]
    (f : ArithmeticFunction R) :
    (∃ F : ℕ →*₀ R, F.toZeroHom = f) ↔
      f 1 = 1 ∧ ∀ a b, f (a * b) = f a * f b := by
  constructor
  · rintro ⟨F, rfl⟩
    exact ⟨map_one F, map_mul F⟩
  · rintro ⟨h1, hm⟩
    exact ⟨{ toFun := f, map_one' := h1, map_mul' := hm, map_zero' := f.map_zero }, rfl⟩

theorem MonoidWithZeroHom.isMultiplicative {R : Type*} [MonoidWithZero R] (f : ℕ →*₀ R) :
    ArithmeticFunction.IsMultiplicative f.toZeroHom :=
  ⟨map_one f, fun _ ↦ map_mul f _ _⟩

/-- The multiples of a nonzero factor among the divisors of a product. -/
theorem Nat.sum_divisors_mul_filter {R : Type*} [AddCommMonoid R]
    {d : ℕ} (hd : d ≠ 0) (n : ℕ) (f : ℕ → R) :
    ∑ m ∈ (d * n).divisors with d ∣ m, f m = ∑ k ∈ n.divisors, f (d * k) := by
  symm
  refine sum_bij' (fun k _ ↦ d * k) (fun m _ ↦ m / d) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    simpa [mem_divisors, hd, Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hd)] using hk
  · intro m hm
    obtain ⟨hm, hdm⟩ := mem_filter.mp hm
    rw [mem_divisors, ← Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hd),
      Nat.mul_div_cancel' hdm]
    exact ⟨dvd_of_mem_divisors hm, right_ne_zero_of_mul (mem_divisors.mp hm).2⟩
  · exact fun _ _ ↦ Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)
  · exact fun m hm ↦ Nat.mul_div_cancel' (mem_filter.mp hm).2

/-- The divisor sum of a multiplicative function is multiplicative, including at zero. -/
theorem ArithmeticFunction.IsMultiplicative.sum_divisors_mul {R : Type*} [CommSemiring R]
    {f : ArithmeticFunction R} (hf : f.IsMultiplicative) {a b : ℕ} (hab : a.Coprime b) :
    ∑ d ∈ (a * b).divisors, f d = (∑ d ∈ a.divisors, f d) * ∑ d ∈ b.divisors, f d := by
  simpa only [coe_mul_zeta_apply] using (hf.mul isMultiplicative_zeta.natCast).map_mul_of_coprime hab

/-- Factor a sum over the multiples of a squarefree integer dividing one of its
powers. The exponent of each prime independently ranges from one to M. -/
theorem MonoidWithZeroHom.prod_sum_prime_powers {R : Type*} [CommSemiring R]
    (f : ℕ →*₀ R) {d : ℕ} (hd : Squarefree d) (M : ℕ) :
    ∏ p ∈ d.primeFactors, ∑ j ∈ Icc 1 M, f (p ^ j) =
      ∑ m ∈ (d ^ M).divisors with d ∣ m, f m := by
  classical
  cases M with
  | zero =>
    by_cases h : d = 1
    · simp [h]
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
    have hdp := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd.ne_zero⟩
    rw [prod_eq_zero hdp (by simp)]
    simp [filter_singleton, h]
  | succ k =>
    let g : ArithmeticFunction R := f.toZeroHom
    have hg : (g * ↑ζ).IsMultiplicative := f.isMultiplicative.mul isMultiplicative_zeta.natCast
    have hp := hg.map_prod (fun p ↦ p ^ k) d.primeFactors (fun _ hi _ hj hij ↦
      ((Nat.coprime_primes (prime_of_mem_primeFactors hi) (prime_of_mem_primeFactors hj)).mpr hij).pow k k)
    rw [prod_pow, Nat.prod_primeFactors_of_squarefree hd] at hp
    rw [pow_succ', Nat.sum_divisors_mul_filter hd.ne_zero]
    simp_rw [map_mul, ← mul_sum]
    change _ = g d * ∑ n ∈ (d ^ k).divisors, g n
    rw [← coe_mul_zeta_apply, hp, ← f.isMultiplicative.prod_primeFactors hd, ← prod_mul_distrib]
    refine prod_congr rfl fun p h ↦ ?_
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow (prime_of_mem_primeFactors h),
      show Icc 1 (k+1) = Ico 1 (k+2) from (Finset.Ico_succ_right_eq_Icc _ _).symm, sum_Ico_eq_sum_range, Nat.succ_sub_one, mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [pow_add, pow_one, map_mul]; rfl

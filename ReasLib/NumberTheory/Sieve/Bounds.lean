/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.NumberTheory.Sieve.Selberg
public import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr

/-!
# Estimates for Selberg's sieve

Group each integer in the sifted range by its squarefree kernel. For a
nonnegative completely multiplicative density the contributions belonging
to one kernel are bounded by the corresponding Selberg term. For reciprocal
density the resulting lower bound is the harmonic sum up to √level.
-/

@[expose] public section
noncomputable section

open Nat Finset ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.omega

namespace BoundingSieve

open Classical in
theorem siftedSum_eq_card_of_primorial (s : BoundingSieve) (hw : ∀ i ∈ s.support, s.weights i = 1)
    {z : ℝ} (hz : 0 ≤ z) (hP : s.prodPrimes = primorial ⌊z⌋₊) :
    s.siftedSum =
      (s.support.filter (fun d ↦ ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ d)).card := by
  rw [siftedSum, ← sum_filter, card_eq_sum_ones, Nat.cast_sum]
  apply sum_congr
  · rw [hP]
    refine filter_congr fun d _ ↦ ⟨fun h p hp hpz ↦ ?_, fun h ↦ ?_⟩
    · exact hp.coprime_iff_not_dvd.mp <|
        h.coprime_dvd_left (hp.dvd_primorial_iff.mpr (le_floor hpz))
    · exact coprime_of_dvd fun p hp hpd ↦ h p hp
        ((le_floor_iff hz).mp (hp.dvd_primorial_iff.mp hpd))
  · exact fun i hi ↦ by simpa only [Nat.cast_one] using hw i (mem_filter.mp hi).1

/-- The finite geometric expansion for the prime support of d is bounded
by the Euler factors of the sieve at d. -/
theorem sum_prime_powers_le_selbergTerms (s : BoundingSieve)
    (f : ℕ →*₀ ℝ) (hf : ∀ n, s.nu n = f n) (h₀ : ∀ n, 0 ≤ f n)
    (M : ℕ) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (∑ m ∈ (d ^ M).divisors with d ∣ m, f m) ≤ s.selbergTerms d := by
  have hsq := s.squarefree_of_dvd_prodPrimes hd
  rw [← f.prod_sum_prime_powers hsq, selbergTerms_apply, hf]
  conv => rhs; lhs; rw [← prod_primeFactors_of_squarefree hsq]
  rw [map_prod, ← prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun p _ ↦ sum_nonneg fun n _ ↦ h₀ _) ?_
  intro p hp
  obtain ⟨hp, hpd, _⟩ := mem_primeFactors.mp hp
  have hu : f p < 1 := by
    rw [← hf]
    exact s.nu_lt_one_of_dvd_prodPrimes (hpd.trans hd) hp.ne_one
  simp_rw [map_pow]
  rw [hf p, ← Ico_add_one_right_eq_Icc, geom_sum_Ico hu.ne (show 1 ≤ M + 1 by omega),
    pow_one, ← div_eq_mul_inv, ← neg_div_neg_eq, neg_sub, neg_sub]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg (h₀ p) _)) (sub_nonneg.mpr hu.le)

end BoundingSieve

namespace SelbergSieve

/-- It suffices to sieve by primes at most the square root of the level.
The exponents in each finite Euler product are bounded by the same cutoff. -/
theorem sum_le_selbergBoundingSum (s : SelbergSieve) (f : ℕ →*₀ ℝ)
    (hf : ∀ n, s.nu n = f n) (h₀ : ∀ n, 0 ≤ f n)
    (hP : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.sqrt s.level → p ∣ s.prodPrimes) :
    (∑ n ∈ Icc 1 ⌊Real.sqrt s.level⌋₊, f n) ≤ s.selbergBoundingSum := by
  let N := ⌊Real.sqrt s.level⌋₊
  let D := s.prodPrimes.divisors.filter fun d : ℕ ↦ (d : ℝ)^2 ≤ s.level
  let E := fun d : ℕ ↦ (d ^ N).divisors.filter (d ∣ ·)
  have hL := zero_le_one.trans s.one_le_level
  have hN : N ≠ 0 := Nat.ne_of_gt (show 1 ≤ N from le_floor (by
    rw [Nat.cast_one, Real.le_sqrt zero_le_one hL, one_pow]
    exact s.one_le_level))
  have hD : Icc 1 N ⊆ D.biUnion E := by
    intro m hm
    obtain ⟨hm, hmN⟩ := mem_Icc.mp hm
    have hm0 := Nat.ne_of_gt hm
    have hms := (le_floor_iff (Real.sqrt_nonneg s.level)).mp hmN
    let d := ∏ p ∈ m.primeFactors, p
    have hd : d ∣ s.prodPrimes := by
      apply (prod_primeFactors_dvd_iff s.toBoundingSieve.prodPrimes_ne_zero).mpr
      intro p hp
      have hp' := prime_of_mem_primeFactors hp
      exact mem_primeFactors.mpr ⟨hp', hP p hp'
        ((Nat.cast_le.mpr (le_of_mem_primeFactors hp)).trans hms), s.toBoundingSieve.prodPrimes_ne_zero⟩
    have hdm : d ∣ m := prod_primeFactors_dvd m
    refine mem_biUnion.mpr ⟨d, mem_filter.mpr ⟨mem_divisors.mpr
      ⟨hd, s.toBoundingSieve.prodPrimes_ne_zero⟩, ?_⟩, mem_filter.mpr ⟨mem_divisors.mpr ⟨?_, ?_⟩, hdm⟩⟩
    · exact (Real.le_sqrt (Nat.cast_nonneg d) hL).mp
        ((Nat.cast_le.mpr (Nat.le_of_dvd hm hdm)).trans hms)
    · exact (dvd_prod_primeFactors_pow_self hm0).trans (pow_dvd_pow d hmN)
    · exact pow_ne_zero _ (ne_zero_of_dvd_ne_zero hm0 hdm)
  calc
    _ ≤ ∑ n ∈ D.biUnion E, f n :=
      sum_le_sum_of_subset_of_nonneg hD fun n _ _ ↦ h₀ n
    _ = ∑ d ∈ D, ∑ n ∈ E d, f n := by
      refine sum_biUnion ?_
      intro i hi j hj hij
      refine disjoint_left.mpr fun n hni hnj ↦ hij (Nat.dvd_antisymm ?_ ?_)
      · exact ((s.toBoundingSieve.squarefree_of_mem_divisors_prodPrimes
          (mem_filter.mp hi).1).dvd_pow_iff_dvd hN).mp
          ((mem_filter.mp hni).2.trans (dvd_of_mem_divisors (mem_filter.mp hnj).1))
      · exact ((s.toBoundingSieve.squarefree_of_mem_divisors_prodPrimes
          (mem_filter.mp hj).1).dvd_pow_iff_dvd hN).mp
          ((mem_filter.mp hnj).2.trans (dvd_of_mem_divisors (mem_filter.mp hni).1))
    _ ≤ _ := by
      rw [selbergBoundingSum, ← sum_filter]
      exact sum_le_sum fun d hd ↦ s.toBoundingSieve.sum_prime_powers_le_selbergTerms f hf h₀ N
        (dvd_of_mem_divisors (mem_filter.mp hd).1)

/-- Reciprocal density gives the full harmonic sum. -/
theorem harmonic_le_selbergBoundingSum (s : SelbergSieve)
    (hf : ∀ n, s.nu n = (n : ℝ)⁻¹)
    (hP : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.sqrt s.level → p ∣ s.prodPrimes) :
    (harmonic ⌊Real.sqrt s.level⌋₊ : ℝ) ≤ s.selbergBoundingSum := by
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast]
  exact s.sum_le_selbergBoundingSum
    (invMonoidWithZeroHom.comp (Nat.castRingHom ℝ).toMonoidWithZeroHom)
    hf (fun n ↦ inv_nonneg.mpr (Nat.cast_nonneg n)) hP

theorem log_div_two_le_selbergBoundingSum (s : SelbergSieve)
    (hf : ∀ n, s.nu n = (n : ℝ)⁻¹)
    (hP : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.sqrt s.level → p ∣ s.prodPrimes) :
    Real.log s.level / 2 ≤ s.selbergBoundingSum := by
  rw [← Real.log_sqrt (zero_le_one.trans s.one_le_level)]
  exact (log_le_harmonic_floor _ (Real.sqrt_nonneg s.level)).trans
    (s.harmonic_le_selbergBoundingSum hf hP)

theorem rem_sum_le_of_const (s : SelbergSieve) (C : ℝ) (hrem : ∀ d > 0, |rem (s := s.toBoundingSieve) d| ≤ C) :
    ∑ d ∈ s.prodPrimes.divisors, (if (d : ℝ) ≤ s.level then (3:ℝ) ^ ω d * |rem (s := s.toBoundingSieve) d| else 0)
      ≤ C * s.level * (1+Real.log s.level)^3 := by
  rw [←Finset.sum_filter]
  trans (∑ d ∈  Finset.filter (fun d:ℕ => ↑d ≤ s.level) (s.prodPrimes.divisors),  3 ^ ω d * C )
  · gcongr with d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    apply hrem d
    apply Nat.pos_of_ne_zero
    apply ne_zero_of_dvd_ne_zero hd.1.2 hd.1.1
  rw [←Finset.sum_mul, mul_comm, mul_assoc]
  gcongr
  · linarith [abs_nonneg <| rem (s := s.toBoundingSieve) 1, hrem 1 (by norm_num)]
  rw [Finset.sum_filter]
  apply Nat.sum_pow_cardDistinctFactors_le_self_mul_log_pow (hx := s.one_le_level)
  apply prodPrimes_squarefree

end SelbergSieve

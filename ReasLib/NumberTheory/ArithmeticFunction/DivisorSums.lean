/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module aux_results
-/
module

public import Mathlib.Algebra.Order.Antidiag.Nat
public import ReasLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.GCongr

/-!
# Weighted sums over the divisors of a squarefree integer

Each of the ω(d) primes of d can be assigned to one of k slots independently.
The harmonic bound applied to those slots controls the sum of k ^ ω(d) / d.
-/

@[expose] public section
open Nat ArithmeticFunction Finset
open scoped ArithmeticFunction.omega ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ArithmeticFunction.IsMultiplicative

theorem apply_eq_zero_of_dvd_squarefree {R : Type*} [MonoidWithZero R]
    {f : ArithmeticFunction R} (hf : f.IsMultiplicative) {m n : ℕ} (hn : Squarefree n)
    (hmn : m ∣ n) (h : f m = 0) : f n = 0 := by
  obtain ⟨k, rfl⟩ := hmn
  rw [hf.map_mul_of_coprime (coprime_of_squarefree_mul hn), h, zero_mul]

theorem map_div_of_dvd_squarefree {R : Type*} [GroupWithZero R]
    {f : ArithmeticFunction R} (hf : f.IsMultiplicative) {m n : ℕ} (hn : Squarefree n)
    (hmn : m ∣ n) (h : f m ≠ 0) : f (n / m) = f n / f m := by
  apply eq_div_iff h |>.mpr
  have hc : (n / m).Coprime m := coprime_of_squarefree_mul (by rwa [Nat.div_mul_cancel hmn])
  rw [← hf.map_mul_of_coprime hc, Nat.div_mul_cancel hmn]

end ArithmeticFunction.IsMultiplicative

namespace ArithmeticFunction

/-- On the divisor lattice of a squarefree integer, the Möbius weights of the
multiples of a divisor sum to zero unless it is the top element. -/
theorem sum_moebius_filter_dvd {R : Type*} [Ring R] {m : ℕ} (hm : Squarefree m) (l : ℕ) :
    (∑ d ∈ m.divisors with l ∣ d, (μ d : R)) = if l = m then (μ l : R) else 0 := by
  by_cases h : l ∣ m
  · obtain ⟨n, rfl⟩ := h
    have hc := coprime_of_squarefree_mul hm
    have hl := left_ne_zero_of_mul hm.ne_zero
    rw [Nat.sum_divisors_mul_filter hl]
    calc
      _ = (μ l : R) * ∑ d ∈ n.divisors, (μ d : R) := by
        rw [mul_sum]
        refine sum_congr rfl fun d hd ↦ ?_
        rw [isMultiplicative_moebius.map_mul_of_coprime
          (hc.coprime_dvd_right (dvd_of_mem_divisors hd)), Int.cast_mul]
      _ = _ := by
        have he : l = l * n ↔ n = 1 := by
          exact ⟨fun h ↦ mul_left_cancel₀ hl (by simpa only [mul_one] using h.symm),
            fun h ↦ by rw [h, mul_one]⟩
        change (μ l : R) * ∑ d ∈ n.divisors, (μ : ArithmeticFunction R) d = _
        rw [if_congr he rfl rfl, ← coe_mul_zeta_apply,
          coe_moebius_mul_coe_zeta, one_apply]
        split <;> simp
  · rw [ite_eq_right (show l ≠ m by rintro rfl; exact h dvd_rfl)]
    exact sum_eq_zero fun d hd ↦ (h (dvd_trans (mem_filter.mp hd).2
      (dvd_of_mem_divisors (mem_filter.mp hd).1))).elim

/-- Restrict the Möbius sum to a divisibility interval inside an ambient divisor set. -/
theorem sum_moebius_Icc_dvd {R : Type*} [Ring R] {P m : ℕ}
    (hP : Squarefree P) (l : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : R) else 0) =
      if l = m then (μ l : R) else 0 := by
  rw [← sum_moebius_filter_dvd (hP.squarefree_of_dvd hm)]
  simp_rw [ite_and, ← sum_filter]
  rw [filter_comm, Nat.divisors_filter_dvd_of_dvd hP.ne_zero hm]

/-- The Möbius-weighted divisor sum is the finite Euler product over the prime support. -/
theorem sum_moebius_pmul_eq_prod_one_sub {R : Type*} [CommRing R]
    {g : ArithmeticFunction R} (hg : g.IsMultiplicative) (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (moebius d : R) * g d = ∏ p ∈ n.primeFactors, (1 - g p) := by
  rw [← sum_filter_of_ne (p := Squarefree), Nat.sum_divisors_filter_squarefree hn, Nat.factors_eq]
  · simp_rw [sub_eq_add_neg]
    rw [prod_one_add]
    refine sum_congr rfl fun t ht ↦ ?_
    have ht' := mem_powerset.mp ht
    rw [t.prod_val, Function.id_def, isMultiplicative_moebius.map_prod_of_subset_primeFactors n t ht',
      hg.map_prod_of_subset_primeFactors n t ht', Int.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun p hp ↦ ?_
    simp [moebius_apply_prime (prime_of_mem_primeFactors (ht' hp))]
  · intro d hd h
    by_contra hsq
    simp [moebius_eq_zero_of_not_squarefree hsq] at h

end ArithmeticFunction

namespace Nat

-- Lemma 3.1 in Heath-Brown's notes
theorem sum_pow_cardDistinctFactors_div_self_le_log_pow {P k : ℕ} (x : ℝ) (hx : 1 ≤ x)
    (hP : Squarefree P) :
    (∑ d ∈ P.divisors, if d ≤ x then (k:ℝ) ^ (ω d) / (d : ℝ) else (0 : ℝ))
    ≤ (1 + Real.log x) ^ k := by
  have hx_pos : 0 < x := by
    linarith
  calc
    _ = ∑ d ∈ P.divisors,
          ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
            if ∏ i, a i = d ∧ d ∣ P then if ↑d ≤ x then (d : ℝ)⁻¹ else 0 else 0 := ?_
    _ = ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          if ∏ i, a i ∣ P then if ↑(∏ i, a i) ≤ x then ∏ i, (a i : ℝ)⁻¹ else 0 else 0 := ?_
    _ ≤ ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          if ↑(∏ i, a i) ≤ x then ∏ i, (a i : ℝ)⁻¹ else 0 := ?_ -- do we need this one?
    _ ≤ ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          ∏ i, if ↑(a i) ≤ x then (a i : ℝ)⁻¹ else 0 := ?_
    _ = ∏ _i : Fin k, ∑ d ∈ P.divisors, if ↑d ≤ x then (d : ℝ)⁻¹ else 0 := by rw [prod_univ_sum]
    _ = (∑ d ∈ P.divisors, if ↑d ≤ x then (d : ℝ)⁻¹ else 0) ^ k := by
      rw [prod_const, Finset.card_fin]
    _ ≤ (1 + Real.log x) ^ k := ?_

  · apply sum_congr rfl; intro d hd
    rw [mem_divisors] at hd
    simp_rw [ite_and];
    rw [← sum_filter, Finset.sum_const, ← finMulAntidiag_eq_piFinset_divisors_filter hd.1 hd.2,
      card_finMulAntidiag_of_squarefree <| hP.squarefree_of_dvd hd.1, ite_eq_left hd.1]
    simp only [div_eq_mul_inv, nsmul_eq_mul, cast_pow, mul_ite, mul_zero]
  · rw [sum_comm]; apply sum_congr rfl; intro a _; rw [sum_eq_single (∏ i, a i)]
    · apply if_ctx_congr _ _ (fun _ => rfl)
      · rw [Iff.comm, iff_and_self]; exact fun _ => rfl
      · intro; rw [cast_prod, ← prod_inv_distrib]
    · exact fun d _ hd_ne ↦ ite_eq_right fun h => hd_ne.symm h.1
    · exact fun h ↦ ite_eq_right fun h' => h (mem_divisors.mpr ⟨h'.2, hP.ne_zero⟩)
  · apply sum_le_sum; intro a _
    by_cases h : (∏ i, a i ∣ P)
    · rw [ite_eq_left h]
    rw [ite_eq_right h]
    split_ifs with h'
    · apply prod_nonneg; intro i _; norm_num
    · rfl
  · apply sum_le_sum; intro a ha
    split_ifs with h
    · gcongr with i hi
      rw [ite_eq_left]
      apply le_trans _ h
      norm_cast
      rw [←prod_erase_mul (a:=i) (h:= hi)]
      apply Nat.le_mul_of_pos_left
      rw [Fintype.mem_piFinset] at ha
      apply prod_pos; intro j _; apply pos_of_mem_divisors (ha j)
    · apply prod_nonneg; intro j _
      split_ifs
      · norm_num
      · rfl
  · rw [←sum_filter]
    apply pow_le_pow_left₀ (sum_nonneg fun d _ ↦ inv_nonneg.mpr (Nat.cast_nonneg d))
    trans (∑ d ∈ Icc 1 (floor x), (d:ℝ)⁻¹)
    · apply sum_le_sum_of_subset_of_nonneg
      · intro d; rw[mem_filter, mem_Icc]
        intro hd
        constructor
        · rw [Nat.succ_le_iff]; exact pos_of_mem_divisors hd.1
        · rw [le_floor_iff hx_pos.le]
          exact hd.2
      · norm_num
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_floor_le_one_add_log x hx

theorem sum_pow_cardDistinctFactors_le_self_mul_log_pow {P h : ℕ} (x : ℝ) (hx : 1 ≤ x)
    (hP : Squarefree P) :
    (∑ d ∈ P.divisors, if ↑d ≤ x then (h : ℝ) ^ ω d else (0 : ℝ)) ≤
      x * (1 + Real.log x) ^ h := by
  trans (∑ d ∈ P.divisors, x * if ↑d ≤ x then (h : ℝ) ^ ω d / d else (0 : ℝ))
  · simp_rw [mul_ite, mul_zero, ←sum_filter]
    gcongr with i hi
    rw [div_eq_mul_inv, mul_comm _ (i:ℝ)⁻¹, ←mul_assoc]
    trans (1*(h:ℝ)^ω i)
    · rw [one_mul]
    gcongr
    rw [mem_filter] at hi
    rw [←div_eq_mul_inv]
    apply one_le_div (by norm_cast; apply Nat.pos_of_mem_divisors hi.1) |>.mpr hi.2
  rw [←mul_sum];
  gcongr
  apply sum_pow_cardDistinctFactors_div_self_le_log_pow x hx hP


end Nat

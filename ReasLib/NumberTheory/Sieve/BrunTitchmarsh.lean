/-
Copyright (c) 2024 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.NumberTheory.Sieve.Bounds
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A Selberg sieve bound for primes in a closed interval

Multiples of d in [x, x+y] are counted by the integers between x/d and
(x+y)/d. The discrepancy from y/d has absolute value at most one for
every positive d, independently of the interval location.
-/

@[expose] public section

open SelbergSieve BoundingSieve
open scoped ArithmeticFunction.omega

noncomputable section
namespace BrunTitchmarsh

/-- Sifting primes ≤ z from the interval [x, x+y] -/
def primeInterSieve (x y z : ℝ) (hz : 1 ≤ z) : SelbergSieve where
  support := Finset.Icc (Nat.ceil x) (Nat.floor (x+y))
  prodPrimes := primorial (Nat.floor z)
  prodPrimes_squarefree := squarefree_primorial _
  weights := fun _ ↦ 1
  weights_nonneg := fun _ ↦ zero_le_one
  totalMass := y
  nu := (invMonoidWithZeroHom.comp (Nat.castRingHom ℝ).toMonoidWithZeroHom).toZeroHom
  nu_mult := MonoidWithZeroHom.isMultiplicative _
  nu_pos_of_prime := fun p hp _ ↦ inv_pos.mpr (show (0 : ℝ) < p by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := fun p hp _ ↦ inv_lt_one_of_one_lt₀ (show (1 : ℝ) < p by exact_mod_cast hp.one_lt)
  level := z
  one_le_level := hz

/-- The number of primes in the interval [a, b] -/
def primesBetween (a b : ℝ) : ℕ :=
  (Finset.Icc (Nat.ceil a) (Nat.floor b)).filter Nat.Prime |>.card

variable (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 1 ≤ z)

open Classical in
theorem siftedSum_eq_card :
    siftedSum (s := (primeInterSieve x y z hz).toBoundingSieve) =
      ((Finset.Icc (Nat.ceil x) (Nat.floor (x+y))).filter
        (fun d ↦ ∀ p : ℕ, p.Prime → p ≤ z → ¬p ∣ d)).card := by
  exact siftedSum_eq_card_of_primorial _ (fun _ _ ↦ rfl) (zero_le_one.trans hz) rfl

open Classical in
theorem primesBetween_subset :
  (Finset.Icc (Nat.ceil x) (Nat.floor (x+y))).filter Nat.Prime ⊆
    (Finset.Icc (Nat.ceil x) (Nat.floor (x+y))).filter
      (fun d ↦ ∀ p : ℕ, p.Prime → p ≤ z → ¬p ∣ d) ∪
      (Finset.Icc 1 (Nat.floor z)) := by
  intro p
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le, Finset.mem_union, and_imp]
  intro hx hxy hp
  by_cases hpz : p ≤ z
  · right
    rw [Nat.le_floor_iff (by linarith)]
    have := hp.ne_zero
    exact ⟨by omega, hpz⟩
  · refine Or.inl ⟨⟨hx, hxy⟩, fun q hq hqz ↦ ?_⟩
    rw [hp.dvd_iff_eq (hq.ne_one)]
    rintro rfl
    exact hpz hqz

theorem primesBetween_le_siftedSum_add :
    primesBetween x (x+y) ≤
      siftedSum (s := (primeInterSieve x y z hz).toBoundingSieve) + z := by
  classical
  trans ↑((Finset.Icc (Nat.ceil x) (Nat.floor (x+y))).filter
      (fun d ↦ ∀ p : ℕ, p.Prime → p ≤ z → ¬p ∣ d) ∪
      (Finset.Icc 1 (Nat.floor z))).card
  · rw [primesBetween]
    exact_mod_cast Finset.card_le_card (primesBetween_subset _ _ _)
  trans ↑((Finset.Icc (Nat.ceil x) (Nat.floor (x+y))).filter
      (fun d ↦ ∀ p : ℕ, p.Prime → p ≤ z → ¬p ∣ d)).card +
      ↑(Finset.Icc 1 (Nat.floor z)).card
  · exact_mod_cast Finset.card_union_le _ _
  rw [siftedSum_eq_card]
  gcongr
  rw [Nat.card_Icc]
  simp only [add_tsub_cancel_right]
  apply Nat.floor_le
  linarith

section Remainder

theorem Ioc_filter_dvd_eq (d a b : ℕ) (hd : d ≠ 0) :
  Finset.filter (fun x ↦ d ∣ x) (Finset.Ioc a b) =
    Finset.image (fun x ↦ x * d) (Finset.Ioc (a / d) (b / d)) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
  constructor
  · intro hn
    rcases hn with ⟨⟨han, hnb⟩, hd⟩
    refine ⟨n/d, ⟨Nat.div_lt_div_of_lt_of_dvd hd han,
      Nat.div_le_div_right (Nat.le_floor hnb)⟩, Nat.div_mul_cancel hd⟩
  · rintro ⟨r, ⟨ha, ha'⟩, rfl⟩
    refine ⟨⟨(Nat.div_lt_iff_lt_mul (by omega)).mp ha, Nat.mul_le_of_le_div d r b ha'⟩,
      Nat.dvd_mul_left d r⟩

theorem card_Ioc_filter_dvd (d a b : ℕ) (hd : d ≠ 0) :
    (Finset.filter (fun x ↦ d ∣ x) (Finset.Ioc a b)).card =
      b / d - a / d := by
  rw [Ioc_filter_dvd_eq _ _ _ hd, Finset.card_image_of_injective _ <| mul_left_injective₀ hd,
    Nat.card_Ioc]

include hx in
theorem multSum_eq (d : ℕ) (hd : d ≠ 0) :
    multSum (s := (primeInterSieve x y z hz).toBoundingSieve) d =
      ↑(⌊x + y⌋₊ / d - (⌈x⌉₊ - 1) / d) := by
  unfold multSum
  rw [primeInterSieve]
  simp only [Finset.sum_boole, Nat.cast_inj]
  trans ↑(Finset.Ioc (Nat.ceil x - 1) (Nat.floor (x+y)) |>.filter (d ∣ ·) |>.card)
  · rw [← Finset.Icc_add_one_left_eq_Ioc, Nat.sub_add_cancel (Nat.one_le_ceil_iff.mpr hx)]
  · rw [BrunTitchmarsh.card_Ioc_filter_dvd _ _ _ hd]

include hx in
theorem rem_eq (d : ℕ) (hd : d ≠ 0) :
    rem (s := (primeInterSieve x y z hz).toBoundingSieve) d =
      ↑(⌊x + y⌋₊ / d - (⌈x⌉₊ - 1) / d) - (↑d)⁻¹ * y := by
  unfold rem
  rw [multSum_eq x y z hx hz d hd]
  rfl

/-- Division by a positive integer commutes with taking the largest natural
number strictly below a positive real cutoff. -/
theorem ceil_sub_one_div {d : ℕ} (hd : d ≠ 0) {x : ℝ} (hx : 0 < x) :
    (⌈x⌉₊ - 1) / d = ⌈x / d⌉₊ - 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hx' := Nat.one_le_ceil_iff.mpr hx
  have hy' := Nat.one_le_ceil_iff.mpr (div_pos hx hd')
  apply eq_of_forall_le_iff
  intro k
  rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd),
    show k * d ≤ ⌈x⌉₊ - 1 ↔ k * d < ⌈x⌉₊ by omega,
    show k ≤ ⌈x / d⌉₊ - 1 ↔ k < ⌈x / d⌉₊ by omega,
    Nat.lt_ceil, Nat.lt_ceil, Nat.cast_mul, lt_div_iff₀ hd']

include hx hy in
theorem abs_rem_le {d : ℕ} (hd : d ≠ 0) :
    |(primeInterSieve x y z hz).toBoundingSieve.rem d| ≤ 1 := by
  rw [rem_eq x y z hx hz d hd, ← Nat.floor_div_natCast, ceil_sub_one_div hd hx]
  have hd' : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have ha := div_pos hx hd'
  have hb := div_pos (add_pos hx hy) hd'
  have hle : x / d ≤ (x + y) / d := by gcongr; linarith
  have h := (Nat.ceil_le_floor_add_one (x / d)).trans
    (Nat.add_le_add_right (Nat.floor_mono hle) 1)
  rw [Nat.cast_sub (by omega), Nat.cast_sub (Nat.one_le_ceil_iff.mpr ha), Nat.cast_one,
    show (d : ℝ)⁻¹ * y = (x+y) / d - x / d by ring, abs_le]
  constructor <;> linarith [Nat.floor_le hb.le, Nat.lt_floor_add_one ((x+y) / d),
    Nat.le_ceil (x / d), Nat.ceil_lt_add_one ha.le]

end Remainder

theorem log_div_two_le_boundingSum :
    Real.log z / 2 ≤ (primeInterSieve x y z hz).selbergBoundingSum := by
  refine log_div_two_le_selbergBoundingSum (primeInterSieve x y z hz) (fun _ ↦ rfl) fun p hp hpz ↦ ?_
  have hs : Real.sqrt z ≤ z := Real.sqrt_le_iff.mpr
    ⟨zero_le_one.trans hz, le_self_pow₀ hz two_ne_zero⟩
  exact hp.dvd_primorial_iff.mpr (Nat.le_floor (hpz.trans hs))

include hx hy in
theorem primeSieve_rem_sum_le :
    ∑ d ∈ (primeInterSieve x y z hz).prodPrimes.divisors,
        (if (d : ℝ) ≤ z then (3:ℝ) ^ ω d *
          |rem (s := (primeInterSieve x y z hz).toBoundingSieve) d| else 0)
      ≤ z * (1 + Real.log z) ^ 3 := by
  simpa only [one_mul, show (primeInterSieve x y z hz).level = z from rfl] using rem_sum_le_of_const (primeInterSieve x y z hz) 1
    (fun d hd ↦ abs_rem_le x y z hx hy hz hd.ne')

include hx hy in
theorem siftedSum_le (hz : 1 < z) :
    siftedSum (s := (primeInterSieve x y z hz.le).toBoundingSieve)
      ≤ 2 * y / Real.log z + z * (1 + Real.log z) ^ 3 := by
  apply le_trans (SelbergSieve.selberg_bound_simple ..)
  calc _ ≤ y / (Real.log z / 2) + z * (1 + Real.log z) ^ 3 := ?_
       _ = _ := by ring
  gcongr
  · linarith [Real.log_pos hz]
  · rfl
  · exact log_div_two_le_boundingSum _ _ _ _
  · exact primeSieve_rem_sum_le x y z hx hy _

include hx hy in
theorem primesBetween_le (hz : 1 < z) :
    primesBetween x (x+y) ≤ 2 * y / Real.log z + 2 * z * (1 + Real.log z) ^ 3 := by
  have : z ≤ z * (1 + Real.log z) ^ 3 := by
    apply le_mul_of_one_le_right
    · linarith
    · apply one_le_pow₀
      linarith [Real.log_nonneg (by linarith)]
  linarith [siftedSum_le _ _ _ hx hy hz, primesBetween_le_siftedSum_add x y z hz.le]

theorem primesBetween_one (n : ℕ) :
    primesBetween 1 n = ((Finset.range (n+1)).filter Nat.Prime).card := by
  rw [primesBetween]
  congr 1
  ext p
  simp only [Nat.ceil_one, Nat.floor_natCast, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range,
    and_congr_left_iff]
  exact fun hp ↦ ⟨fun h ↦ by omega,
    fun h ↦ ⟨by have := hp.pos; omega, by omega⟩⟩

theorem primesBetween_mono_right (a b c : ℝ) (hbc : b ≤ c) :
    primesBetween a b ≤ primesBetween a c := by
  dsimp only [primesBetween]
  refine Finset.card_le_card fun p ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le, and_imp]
  exact fun ha hb hp ↦ ⟨⟨ha, hb.trans (Nat.floor_mono hbc)⟩, hp⟩

theorem card_range_filter_prime_le (N : ℕ) :
    ((Finset.range N).filter Nat.Prime).card ≤
      4 * (N / Real.log N) + 2 * (N ^ (1/2 : ℝ) * (1 + 1/2 * Real.log N) ^ 3) := by
  trans ↑((Finset.range (N+1)).filter Nat.Prime).card
  · norm_cast
    refine Finset.card_le_card fun n ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_range, and_imp]
    exact fun hnN hp ↦ ⟨by omega, hp⟩
  rw [← primesBetween_one]
  by_cases hN : N = 0
  · simp [hN, primesBetween]
  by_cases hN : N = 1
  · simp (config := {decide:=true}) [hN, primesBetween]
  have h : primesBetween 1 (1 + N) ≤
      2 * (N / Real.log (N ^ (1/2 : ℝ))) +
        2 * (N ^ (1 / 2 : ℝ) * (1 + Real.log (N ^ (1/2 : ℝ))) ^ 3) := by
    convert (primesBetween_le 1 N (N ^ (1/2 : ℝ)) (by norm_num) (by norm_cast; omega)
      (Real.one_lt_rpow (by norm_cast; omega) (by norm_num))) using 1
    ring
  calc
    _ ≤ (primesBetween 1 (1+N):ℝ) := by
      norm_cast
      apply primesBetween_mono_right
      norm_cast
      omega
    _ ≤ _ := by
      rw [Real.log_rpow (by norm_num; omega)] at h
      convert h using 2
      ring

end BrunTitchmarsh

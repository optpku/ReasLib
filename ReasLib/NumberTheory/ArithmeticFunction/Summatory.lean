/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.NumberTheory.ArithmeticFunction.PowerDivisors
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.Positivity

/-!
# Summatory arithmetic functions

Dirichlet convolution sums over lattice points in a hyperbola. Cutting the
first coordinate at `x / K` leaves a tail with only `K - 1` rows. For sums
over square divisors the other coordinate is cut off at `√x`. These formulas
apply over arbitrary ordered fields with a floor operation.
-/

@[expose] public section

namespace ArithmeticFunction

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

section Basic

variable {α : Type*} [Semiring α] [LinearOrder α] [FloorSemiring α]
  {R : Type*} [Semiring R]

/-- The summatory function of `f`, indexed by positive integers at most `x`.
For the Möbius function this is the Mertens function. -/
def summatory (f : ArithmeticFunction R) (x : α) : R := ∑ n ∈ Ioc 0 ⌊x⌋₊, f n

theorem summatory_eq_sum_Icc (f : ArithmeticFunction R) (x : α) :
    f.summatory x = ∑ n ∈ Icc 1 ⌊x⌋₊, f n := by
  exact congrArg (fun s ↦ ∑ n ∈ s, f n) (Icc_succ_left_eq_Ioc 0 ⌊x⌋₊).symm

theorem summatory_eq_sum_Iic (f : ArithmeticFunction R) (x : α) :
    f.summatory x = ∑ n ∈ Iic ⌊x⌋₊, f n := by
  rw [Iic_eq_Icc, bot_eq_zero, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), map_zero, zero_add]
  rfl

theorem summatory_eq_zero_of_lt_one (f : ArithmeticFunction R) {x : α} (hx : x < 1) :
    f.summatory x = 0 := by simp [summatory, Nat.floor_eq_zero.mpr hx]

theorem summatory_one {x : α} (hx : 1 ≤ x) :
    (1 : ArithmeticFunction R).summatory x = 1 := by
  simp [summatory, one_apply, hx.not_gt]

theorem summatory_zeta (x : α) :
    (ζ : ArithmeticFunction R).summatory x = ⌊x⌋₊ := by
  rw [summatory, sum_congr rfl (g := fun _ ↦ (1 : R))
    (fun n hn ↦ by simp [zeta_apply_ne (mem_Ioc.mp hn).1.ne'])]
  simp

end Basic

variable {α : Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α] [FloorSemiring α]

/-- Partial sums of a Dirichlet convolution, with real or rational cutoff. -/
theorem summatory_mul {R : Type*} [Semiring R] (f g : ArithmeticFunction R) (x : α) :
    (f * g).summatory x = ∑ n ∈ Ioc 0 ⌊x⌋₊, f n * g.summatory (x / n) := by
  simp only [summatory, sum_Ioc_mul_eq_sum_sum, Nat.floor_div_natCast]

/-- The part of a convolution sum above `x / K` is a finite sum of differences
of values of the first summatory function. -/
theorem sum_Ioc_mul_summatory_tail {R : Type*} [Ring R] (f g : ArithmeticFunction R)
    (x : α) {K : ℕ} (hK : 0 < K) :
    (∑ n ∈ Ioc ⌊x / K⌋₊ ⌊x⌋₊, f n * g.summatory (x / n)) =
      ∑ k ∈ Ico 1 K, (f.summatory (x / k) - f.summatory (x / K)) * g k := by
  let N := ⌊x⌋₊
  have tr {n k : ℕ} (hn : 0 < n) (hk : 0 < k) : k ≤ N / n ↔ n ≤ N / k := by
    rw [Nat.le_div_iff_mul_le hn, Nat.le_div_iff_mul_le hk, mul_comm]
  have hdiff (k : ℕ) (hk : k ∈ Ico 1 K) :
      f.summatory (x / k) - f.summatory (x / K) = ∑ n ∈ Ioc (N / K) (N / k), f n := by
    have hle : N / K ≤ N / k := Nat.div_le_div_left (mem_Ico.mp hk).2.le (mem_Ico.mp hk).1
    simp only [summatory, Nat.floor_div_natCast]
    exact sub_eq_iff_eq_add.mpr ((sum_Ioc_consecutive f (Nat.zero_le _) hle).symm.trans
      (add_comm _ _))
  rw [sum_congr rfl (g := fun k ↦ (∑ n ∈ Ioc (N / K) (N / k), f n) * g k)
    (fun k hk ↦ congrArg (· * g k) (hdiff k hk))]
  simp only [summatory, Nat.floor_div_natCast, mul_sum, sum_mul]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun a _ ↦ ⟨a.2, a.1⟩) (fun a _ ↦ ⟨a.2, a.1⟩) ?_ ?_
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · rintro ⟨n,k⟩ h
    simp only [mem_sigma, mem_Ioc, mem_Ico] at h ⊢
    have hn := (tr (Nat.zero_le _ |>.trans_lt h.1.1) h.2.1).mp h.2.2
    exact ⟨⟨h.2.1, lt_of_not_ge fun hge ↦ h.1.1.not_ge
      (hn.trans (Nat.div_le_div_left hge hK))⟩, h.1.1, hn⟩
  · rintro ⟨k,n⟩ h
    simp only [mem_sigma, mem_Ioc, mem_Ico] at h ⊢
    exact ⟨⟨h.2.1, h.2.2.trans (Nat.div_le_self _ _)⟩, h.1.1,
      (tr (Nat.zero_le _ |>.trans_lt h.2.1) h.1.1).mpr h.2.2⟩

/-- Summing over square divisors groups the hyperbola by its shorter coordinate. -/
theorem summatory_powDivisorConvolution_two {R : Type*} [CommSemiring R]
    (f g : ArithmeticFunction R) (x : α) :
    (powDivisorConvolution 2 f g).summatory x =
      ∑ d ∈ Icc 1 (Nat.sqrt ⌊x⌋₊), f d * g.summatory (x / (d : α) ^ 2) := by
  simp only [summatory_eq_sum_Icc, powDivisorConvolution_apply, ← Nat.cast_pow,
    Nat.floor_div_natCast, mul_sum]
  exact Nat.sum_sq_divisors _ (fun d k ↦ f d * g k)

theorem summatory_liouville (x : α) :
    liouville.summatory x =
      ∑ d ∈ Icc 1 (Nat.sqrt ⌊x⌋₊), moebius.summatory (x / (d : α) ^ 2) := by
  rw [liouville_eq_powDivisorConvolution, summatory_powDivisorConvolution_two]
  exact sum_congr rfl fun d hd ↦ by simp [zeta_apply_ne (Nat.ne_of_gt (mem_Icc.mp hd).1)]

section OrderedField

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-- A coefficient bound of one bounds the sum by its cutoff. -/
theorem abs_summatory_intCast_le {f : ArithmeticFunction ℤ} (h : ∀ n, |f n| ≤ 1)
    {x : 𝕜} (hx : 0 ≤ x) : |(f.summatory x : 𝕜)| ≤ x := by
  rw [summatory, Int.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (g := fun _ ↦ (1 : 𝕜)) fun n _ ↦ by exact_mod_cast h n).trans
  simpa using Nat.floor_le hx

/-- Summing Möbius inversion over all positive integers at most `x`. -/
theorem sum_moebius_mul_floor {x : 𝕜} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, (μ n : 𝕜) * ⌊x / n⌋ = 1 := by
  have he := summatory_mul μ (ζ : ArithmeticFunction ℤ) x
  rw [moebius_mul_coe_zeta, summatory_one hx] at he
  have h (n : ℕ) := Int.natCast_floor_eq_floor (show 0 ≤ x / n by positivity)
  simp_rw [summatory_zeta, h] at he
  exact_mod_cast he.symm

/-- Discarding fractional parts in a sum weighted by `μ` costs at most one
per term. The cutoff function may depend on the summation index. -/
theorem abs_sum_moebius_mul_fract_le (s : Finset ℕ) (u : ℕ → 𝕜) :
    |∑ n ∈ s, (μ n : 𝕜) * Int.fract (u n)| ≤ #s := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _n ∈ s, (1 : 𝕜) := sum_le_sum fun n _ ↦ by
      rw [abs_mul, abs_of_nonneg (Int.fract_nonneg (u n))]
      exact (mul_le_of_le_one_left (Int.fract_nonneg _)
        (by exact_mod_cast abs_moebius_le_one (n := n))).trans (Int.fract_lt_one _).le
    _ = _ := by simp

omit [IsStrictOrderedRing 𝕜] in
theorem mul_sum_moebius_div_sub_sum_floor (s : Finset ℕ) (x : 𝕜) :
    x * (∑ n ∈ s, (μ n : 𝕜) / n) - ∑ n ∈ s, (μ n : 𝕜) * ⌊x / n⌋ =
      ∑ n ∈ s, (μ n : 𝕜) * Int.fract (x / n) := by
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← Int.self_sub_fract]
  ring

/-- The normalized partial sums of Möbius are uniformly bounded. The estimate
works over any linearly ordered field with a floor operation. -/
theorem abs_sum_moebius_div_le_one (N : ℕ) :
    |∑ n ∈ Ioc 0 N, (μ n : 𝕜) / n| ≤ 1 := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hne : (N : 𝕜) ≠ 0 := by positivity
  have hm : N ∈ Ioc 0 N := mem_Ioc.mpr ⟨hN, le_rfl⟩
  have hf := sum_moebius_mul_floor (x := (N : 𝕜)) (Nat.one_le_cast.mpr hN)
  rw [Nat.floor_natCast] at hf
  have he := mul_sum_moebius_div_sub_sum_floor (Ioc 0 N) (N : 𝕜)
  rw [hf, ← add_sum_erase _ (fun n ↦ (μ n : 𝕜) * Int.fract ((N : 𝕜) / n)) hm,
    div_self hne, Int.fract_one, mul_zero, zero_add] at he
  have hb := abs_sum_moebius_mul_fract_le ((Ioc 0 N).erase N) (fun n ↦ (N : 𝕜) / n)
  rw [← he, card_erase_of_mem hm, Nat.card_Ioc, Nat.sub_zero, Nat.cast_sub hN, Nat.cast_one] at hb
  apply le_of_mul_le_mul_left _ (show 0 < (N : 𝕜) by positivity)
  rw [mul_one, ← abs_of_pos (show 0 < (N : 𝕜) by positivity), ← abs_mul, abs_le,
    abs_of_pos (show 0 < (N : 𝕜) by positivity)]
  rw [abs_le] at hb
  constructor <;> linarith

end OrderedField

end ArithmeticFunction

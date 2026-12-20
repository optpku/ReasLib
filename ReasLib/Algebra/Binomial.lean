/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zaiwen Wen, Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Binomial identities

A power of `x - a` expands in powers of `x - b` with binomial coefficients
expressed as factorial ratios. Over the complex numbers, the generalized
binomial coefficient at exponent `-1/2`, multiplied by `(-1)^n`, equals the
central binomial coefficient divided by `4^n`.

The module also computes the first and second moments of the finite binomial
weights with any real parameter `x`. They are `n * x` and
`(n * x)^2 + n * x * (1 - x)`, respectively.

## References

* Terence Tao, *Analysis II* (2022), Section 4.2, for the shifted-power expansion.
* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 3
  for the generalized binomial series and Chapter 5 for binomial moments.
-/

@[expose] public section

namespace ReasLib

/-- A shifted real power expands about another center with factorial-ratio binomial coefficients. -/
theorem sub_pow_eq_sum_factorial_div
    (a b : ℝ) (n : ℕ) (x : ℝ) :
    (x - a) ^ n =
      Finset.sum (Finset.range (n + 1))
        (fun m =>
          ((Nat.factorial n : ℝ) /
              ((Nat.factorial m : ℝ) * (Nat.factorial (n - m) : ℝ))) *
            (b - a) ^ (n - m) * (x - b) ^ m) := by
  calc
    (x - a) ^ n = ((x - b) + (b - a)) ^ n := by ring
    _ =
        Finset.sum (Finset.range (n + 1))
          (fun m =>
            (x - b) ^ m * (b - a) ^ (n - m) * (Nat.choose n m : ℝ)) := by
            simpa using add_pow (x - b) (b - a) n
    _ =
        Finset.sum (Finset.range (n + 1))
          (fun m =>
            ((Nat.factorial n : ℝ) /
                ((Nat.factorial m : ℝ) * (Nat.factorial (n - m) : ℝ))) *
              (b - a) ^ (n - m) * (x - b) ^ m) := by
            refine Finset.sum_congr rfl ?_
            intro m hm
            have hmle : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
            rw [Nat.cast_choose (K := ℝ) hmle]
            simp [mul_assoc, mul_left_comm, mul_comm]

/-- The generalized binomial coefficients at exponent `-1/2` satisfy a one-step recurrence
with ratio `-(2 * n + 1) / (2 * (n + 1))`. -/
private theorem choose_neg_half_succ (n : ℕ) :
    Ring.choose (((-((1 : ℝ) / 2) : ℝ) : ℂ)) (n + 1) =
      -(((2 * n + 1 : ℂ) / (2 * (n + 1))) *
        Ring.choose (((-((1 : ℝ) / 2) : ℝ) : ℂ)) n) := by
  -- Clear the factorial denominator using the descending Pochhammer recurrence.
  have hrec : (n + 1 : ℂ) * Ring.choose (((-((1 : ℝ) / 2) : ℝ) : ℂ)) (n + 1) =
      (((-((1 : ℝ) / 2) : ℝ) : ℂ) - n) * Ring.choose (((-((1 : ℝ) / 2) : ℝ) : ℂ)) n := by
    have hdesc :=
      congrArg (fun p : Polynomial ℤ ↦ p.smeval (((-((1 : ℝ) / 2) : ℝ) : ℂ)))
        (descPochhammer_succ_right ℤ n)
    simp only [Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast, pow_zero, nsmul_eq_mul, mul_one] at hdesc
    rw [Ring.descPochhammer_eq_factorial_smul_choose,
      Ring.descPochhammer_eq_factorial_smul_choose] at hdesc
    simp only [nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hdesc
    have hfac : ((n.factorial : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero n
    exact (mul_right_injective₀ hfac) <| by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hdesc
  have hsucc : (n + 1 : ℂ) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero n
  -- Multiply by `n + 1` to avoid divisions, then solve the resulting scalar identity.
  apply_fun (fun z : ℂ ↦ z * (n + 1 : ℂ)) using mul_left_injective₀ hsucc
  calc
    Ring.choose (((-((1 : ℝ) / 2) : ℝ) : ℂ)) (n + 1) * (n + 1 : ℂ)
        = (((-((1 : ℝ) / 2) : ℝ) : ℂ) - n) *
            Ring.choose (((-((1 : ℝ) / 2) : ℝ) : ℂ)) n := by
            simpa [mul_comm] using hrec
    _ = -(((2 * n + 1 : ℂ) / (2 * (n + 1))) *
            Ring.choose (((-((1 : ℝ) / 2) : ℝ) : ℂ)) n) * (n + 1 : ℂ) := by
          simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
            Complex.ofReal_ofNat]
          field_simp [hsucc]
          ring

/-- After scaling by successive powers of `4`, adjacent central binomial coefficients
have ratio `(2 * n + 1) / (2 * (n + 1))`. -/
private theorem centralBinom_succ_scaled (n : ℕ) :
    ((2 * n + 1 : ℂ) / (2 * (n + 1))) * (Nat.choose (2 * n) n : ℂ) =
      (Nat.choose (2 * (n + 1)) (n + 1) : ℂ) * (4 : ℂ)⁻¹ := by
  -- Cast the natural recurrence for central binomial coefficients into `ℂ`.
  have hcb : ((n + 1 : ℂ) * (Nat.choose (2 * (n + 1)) (n + 1) : ℂ)) =
      (2 * (2 * n + 1) : ℂ) * (Nat.choose (2 * n) n : ℂ) := by
    have h := Nat.succ_mul_centralBinom_succ n
    simp only [Nat.centralBinom_eq_two_mul_choose] at h
    exact_mod_cast h
  have hsucc : (n + 1 : ℂ) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero n
  have htwo : (2 : ℂ) ≠ 0 := by
    norm_num
  -- Clear the two denominators and use the natural recurrence.
  rw [div_mul_eq_mul_div, ← div_eq_mul_inv]
  apply (div_eq_div_iff (mul_ne_zero htwo hsucc) (by norm_num)).2
  calc
    (2 * n + 1 : ℂ) * (Nat.choose (2 * n) n : ℂ) * 4 =
        2 * ((2 * (2 * n + 1) : ℂ) * (Nat.choose (2 * n) n : ℂ)) := by ring
    _ = (Nat.choose (2 * (n + 1)) (n + 1) : ℂ) * (2 * (n + 1)) := by
      rw [← hcb]
      ring

/-- The generalized binomial coefficient at exponent `-1/2`, multiplied by `(-1)^n`,
equals the central binomial coefficient divided by `4^n`. -/
public theorem choose_neg_half_mul_neg_one_pow (n : ℕ) :
    Ring.choose (((-((1 : ℝ) / 2) : ℝ) : ℂ)) n * (-1 : ℂ) ^ n =
      (Nat.choose (2 * n) n : ℂ) * (4 : ℂ)⁻¹ ^ n := by
  induction n with
  | zero =>
      -- Both sides start with the constant coefficient `1`.
      simp
  | succ n ih =>
      -- Advance both coefficient sequences by their matching recurrences.
      calc
        Ring.choose (((-((1 : ℝ) / 2) : ℝ) : ℂ)) (n + 1) * (-1 : ℂ) ^ (n + 1)
            = ((2 * n + 1 : ℂ) / (2 * (n + 1))) *
                (Ring.choose (((-((1 : ℝ) / 2) : ℝ) : ℂ)) n * (-1 : ℂ) ^ n) := by
                  rw [pow_succ, choose_neg_half_succ]
                  ring
        _ = ((2 * n + 1 : ℂ) / (2 * (n + 1))) *
              ((Nat.choose (2 * n) n : ℂ) * (4 : ℂ)⁻¹ ^ n) := by
                rw [ih]
        _ = (((2 * n + 1 : ℂ) / (2 * (n + 1))) * (Nat.choose (2 * n) n : ℂ)) *
              (4 : ℂ)⁻¹ ^ n := by
                ring
        _ = ((Nat.choose (2 * (n + 1)) (n + 1) : ℂ) * (4 : ℂ)⁻¹) *
              (4 : ℂ)⁻¹ ^ n := by
                rw [centralBinom_succ_scaled]
        _ = (Nat.choose (2 * (n + 1)) (n + 1) : ℂ) * (4 : ℂ)⁻¹ ^ (n + 1) := by
              rw [pow_succ]
              ring

open scoped BigOperators

private theorem sum_range_binomial_weight (n : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) = 1 := by
  have h : x + (1 - x) = 1 := by ring
  simpa only [h, one_pow, mul_comm (n.choose _ : ℝ), mul_assoc] using
    (add_pow x (1 - x) n).symm

/-- For any real parameter `x`, the first moment of the finite binomial weights
`(n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)` is `x * n`. -/
theorem sum_range_binomial_weight_mul (n : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) * (k : ℝ)) =
      x * (n : ℝ) := by
  cases n with
  | zero => simp
  | succ n =>
      calc
        _ = (x * (n + 1 : ℝ)) *
            (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) := by
              rw [Finset.sum_range_succ']
              simp only [Nat.cast_zero, mul_zero, add_zero]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hchoose :
                  (((n + 1).choose (k + 1) : ℕ) : ℝ) * (k + 1 : ℝ) =
                    (n + 1 : ℝ) * (n.choose k : ℝ) := by
                exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
              simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_add_right, pow_succ]
              calc
                _ = (((n + 1).choose (k + 1) : ℕ) : ℝ) * (k + 1 : ℝ) *
                    (x ^ k * x * (1 - x) ^ (n - k)) := by ring
                _ = _ := by rw [hchoose]; ring
        _ = _ := by rw [sum_range_binomial_weight, mul_one, Nat.cast_succ]

private theorem sum_range_binomial_weight_mul_pred (n : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) * (k : ℝ) * ((k : ℝ) - 1)) =
      (x * (n : ℝ)) * (x * ((n : ℝ) - 1)) := by
  cases n with
  | zero => simp
  | succ n =>
      calc
        _ = (x * (n + 1 : ℝ)) *
            (∑ k ∈ Finset.range (n + 1),
              (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) * (k : ℝ)) := by
                rw [Finset.sum_range_succ']
                simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                have hchoose :
                    (((n + 1).choose (k + 1) : ℕ) : ℝ) * (k + 1 : ℝ) =
                      (n + 1 : ℝ) * (n.choose k : ℝ) := by
                  exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
                simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_add_right, pow_succ]
                calc
                  _ = (((n + 1).choose (k + 1) : ℕ) : ℝ) * (k + 1 : ℝ) *
                      (x ^ k * x * (1 - x) ^ (n - k) * (k : ℝ)) := by ring
                  _ = _ := by rw [hchoose]; ring
        _ = _ := by rw [sum_range_binomial_weight_mul, Nat.cast_succ, add_sub_cancel_right]

/-- For any real parameter `x`, the second moment of the finite binomial weights
`(n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)` is `(x * n) ^ 2 + x * (1 - x) * n`. -/
theorem sum_range_binomial_weight_mul_sq (n : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) * (k : ℝ) ^ 2) =
      (x * (n : ℝ)) ^ 2 + x * (1 - x) * (n : ℝ) := by
  calc
    _ = ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) * (k : ℝ) * ((k : ℝ) - 1) +
          (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) * (k : ℝ)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
    _ = _ := by
      rw [Finset.sum_add_distrib, sum_range_binomial_weight_mul_pred, sum_range_binomial_weight_mul]
      ring

end ReasLib

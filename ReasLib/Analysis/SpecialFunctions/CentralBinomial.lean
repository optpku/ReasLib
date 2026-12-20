/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The asymptotic size of the central binomial coefficient

The square of `choose (2 * n) n / 4^n` equals the reciprocal of
`(2 * n + 1) * W n`, where `W n` is the finite Wallis product.
The Wallis limit then gives convergence of the normalized coefficient
multiplied by `√n` to `1 / √π`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open Filter

namespace Real

/-- The squared central binomial coefficient normalized by `4^n` is the reciprocal of
`(2n + 1) W n`, where `W n` is the finite Wallis product. -/
theorem centralBinom_div_four_pow_sq_eq_wallis (n : ℕ) :
    (((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) ^ 2) =
      1 / ((((2 * n + 1 : ℕ) : ℝ) * Real.Wallis.W n) : ℝ) := by
  -- Proof comment: rewrite the central binomial coefficient through factorials and then compare
  -- the resulting expression with the closed factorial formula for `Real.Wallis.W n`.
  have hChoose :
      (Nat.choose (2 * n) n : ℝ) =
        (Nat.factorial (2 * n) : ℝ) / ((Nat.factorial n : ℝ) * (Nat.factorial n : ℝ)) := by
    have hFact : ((Nat.factorial n : ℝ) * (Nat.factorial n : ℝ)) ≠ 0 := by
      positivity
    apply (eq_div_iff hFact).2
    have hChooseNat :
        ((n + n).choose n : ℝ) * (Nat.factorial n : ℝ) * (Nat.factorial n : ℝ) =
          (Nat.factorial (n + n) : ℝ) := by
      exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n n
    ring_nf at hChooseNat ⊢
    simpa [two_mul] using hChooseNat
  have hPow :
      ((4 : ℝ) ^ n) ^ (2 : ℕ) = (2 : ℝ) ^ (4 * n) := by
    calc
      ((4 : ℝ) ^ n) ^ (2 : ℕ) = (4 : ℝ) ^ (n * 2) := by rw [pow_mul]
      _ = (4 : ℝ) ^ (2 * n) := by congr 1; ring
      _ = ((4 : ℝ) ^ (2 : ℕ)) ^ n := by rw [pow_mul]
      _ = (2 : ℝ) ^ (4 * n) := by norm_num [pow_mul]
  rw [pow_two, hChoose, Real.Wallis.W_eq_factorial_ratio]
  -- Proof comment: all remaining factors are explicit nonzero real numbers, so `field_simp`
  -- reduces the identity to a polynomial normalization.
  field_simp
  rw [← hPow]
  have hNat : (((2 * n + 1 : ℕ) : ℝ)) = 2 * (n : ℝ) + 1 := by
    norm_num
  rw [hNat]
  simp [mul_comm]

/-- The central binomial coefficient normalized by `4^n` and multiplied by `√n`
converges to `1 / √π`. -/
theorem tendsto_sqrt_mul_centralBinom_div_four_pow :
    Tendsto
      (fun n : ℕ ↦
        Real.sqrt (n : ℝ) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n))
      atTop
      (nhds (1 / Real.sqrt Real.pi)) := by
  -- Proof comment: first identify the square of the normalized term with the Wallis-product
  -- expression `n / ((2n + 1) W_n)`, whose limit is `1 / π`.
  let a : ℕ → ℝ := fun n ↦
    Real.sqrt (n : ℝ) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n)
  have hsqEq :
      ∀ n : ℕ, (a n) ^ (2 : ℕ) = (n : ℝ) / ((((2 * n + 1 : ℕ) : ℝ) * Real.Wallis.W n)) := by
    intro n
    dsimp [a]
    rw [mul_pow]
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [centralBinom_div_four_pow_sq_eq_wallis]
    ring
  have hsqWallis :
      Tendsto
        (fun n : ℕ ↦ (n : ℝ) / ((((2 * n + 1 : ℕ) : ℝ) * Real.Wallis.W n)))
        atTop
        (nhds (1 / Real.pi)) := by
    have hWallisInv :
        Tendsto (fun n : ℕ ↦ (Real.Wallis.W n)⁻¹) atTop (nhds ((Real.pi / 2)⁻¹)) := by
      exact Real.Wallis.tendsto_W_nhds_pi_div_two.inv₀ (by positivity)
    have hRatio :
        Tendsto (fun n : ℕ ↦ (n : ℝ) / (2 * (n : ℝ) + 1)) atTop (nhds (1 / 2)) := by
      simpa using Stirling.tendsto_self_div_two_mul_self_add_one
    convert hRatio.mul hWallisInv using 1
    · ext n
      field_simp [ne_of_gt (Real.Wallis.W_pos n)]
      congr 1
      simpa [mul_comm]
    · field_simp [Real.pi_ne_zero]
  have hsq :
      Tendsto (fun n : ℕ ↦ (a n) ^ (2 : ℕ)) atTop (nhds (1 / Real.pi)) := by
    simpa [hsqEq] using hsqWallis
  have hnonneg : ∀ n : ℕ, 0 ≤ a n := by
    intro n
    dsimp [a]
    refine mul_nonneg ?_ ?_
    · exact Real.sqrt_nonneg _
    · refine div_nonneg ?_ ?_
      · positivity
      · positivity
  -- Proof comment: since every term is nonnegative, the original sequence is the square root of
  -- its squared sequence, so continuity of `Real.sqrt` transfers the limit.
  have hsqrt :
      Tendsto (fun n : ℕ ↦ Real.sqrt ((a n) ^ (2 : ℕ))) atTop (nhds (Real.sqrt (1 / Real.pi))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  have hsqrtEq : (fun n : ℕ ↦ Real.sqrt ((a n) ^ (2 : ℕ))) = a := by
    funext n
    rw [show (a n) ^ (2 : ℕ) = (a n) ^ 2 by norm_num]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (hnonneg n)]
  have hsqrtPi : Real.sqrt (1 / Real.pi) = 1 / Real.sqrt Real.pi := by
    rw [Real.sqrt_div (by positivity)]
    simp
  rw [hsqrtEq] at hsqrt
  simpa [a, hsqrtPi] using hsqrt

end Real

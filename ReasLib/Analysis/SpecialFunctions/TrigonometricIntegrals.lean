/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orthogonality of sine modes

On `[0, π]`, the integral of `cos (k * θ)` vanishes for every nonzero integer
frequency `k`. The product-to-sum identity then gives orthonormality of the
sine modes with frequencies `n + 1` and normalization `√(2 / π)`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 18.
-/

public section

open Real MeasureTheory

namespace intervalIntegral

/-- The interval integral of `cos (k * θ)` over `[0, π]` vanishes for
every nonzero integer frequency `k`. -/
lemma integral_cos_int_mul_eq_zero {k : ℤ} (hk : k ≠ 0) :
    ∫ θ in 0..π, Real.cos (k * θ) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hcomp :
      ∫ θ in 0..π, Real.cos (k * θ) = (k : ℝ)⁻¹ • ∫ θ in 0..(k : ℝ) * π, Real.cos θ := by
    simpa using (intervalIntegral.integral_comp_mul_left (f := Real.cos) (a := (0 : ℝ))
      (b := π) (c := (k : ℝ)) hk')
  -- Rescale the interval so that the primitive of `cos` can be evaluated at `k * π`.
  rw [hcomp, integral_cos, Real.sin_int_mul_pi, Real.sin_zero, sub_zero, smul_zero]

/-- The normalized product of two sine modes can be rewritten as a
difference of cosine modes. -/
private lemma twoDivPi_mul_sin_int_mul_sin_int (a b : ℤ) (θ : ℝ) :
    (2 / π) * sin (a * θ) * sin (b * θ) =
      (1 / π) * (Real.cos ((a - b) * θ) - Real.cos ((a + b) * θ)) := by
  have hsub : (a : ℝ) * θ - (b : ℝ) * θ = ((a : ℝ) - (b : ℝ)) * θ := by
    ring
  have hadd : (a : ℝ) * θ + (b : ℝ) * θ = ((a : ℝ) + (b : ℝ)) * θ := by
    ring
  calc
    (2 / π) * sin (a * θ) * sin (b * θ) =
        (1 / π) * (2 * sin (a * θ) * sin (b * θ)) := by
          ring
    _ = (1 / π) * (Real.cos (((a : ℝ) * θ) - ((b : ℝ) * θ)) -
        Real.cos (((a : ℝ) * θ) + ((b : ℝ) * θ))) := by
          rw [Real.two_mul_sin_mul_sin]
    _ = (1 / π) * (Real.cos ((a - b) * θ) - Real.cos ((a + b) * θ)) := by
          rw [hsub, hadd]

/-- The normalized sine family
`θ ↦ √(2 / π) * sin (((n : ℤ) + 1) * θ)` is orthonormal on `[0, π]`. -/
lemma integral_sin_succ_mul_sin_succ (m n : ℕ) :
    ∫ θ in 0..π,
      ((2 / π) * sin ((((m : ℤ) + 1 : ℤ)) * θ) * sin ((((n : ℤ) + 1 : ℤ)) * θ)) =
      if m = n then 1 else 0 := by
  by_cases hmn : m = n
  · subst hmn
    let a : ℤ := (m : ℤ) + 1
    have hm_pos : 0 < ((m : ℤ) + 1) := by
      exact_mod_cast Nat.succ_pos m
    have hsum_ne : a + a ≠ 0 := by
      dsimp [a]
      linarith
    have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 π := by
      exact Continuous.intervalIntegrable continuous_const 0 π
    have hcos_int : IntervalIntegrable (fun θ : ℝ ↦ Real.cos ((a + a) * θ)) volume 0 π := by
      apply Continuous.intervalIntegrable
      fun_prop
    have hcos_sum_zero : ∫ θ in 0..π, Real.cos ((↑a + ↑a) * θ) = 0 := by
      simpa [Int.cast_add] using integral_cos_int_mul_eq_zero (k := a + a) hsum_ne
    -- Rewrite the square of a sine using the product-to-sum identity.
    calc
      ∫ θ in 0..π, (2 / π) * sin ((((m : ℤ) + 1 : ℤ)) * θ) * sin ((((m : ℤ) + 1 : ℤ)) * θ) =
          ∫ θ in 0..π, (1 / π) * (1 - Real.cos ((a + a) * θ)) := by
            refine integral_congr ?_
            intro θ hθ
            simpa [a] using twoDivPi_mul_sin_int_mul_sin_int a a θ
      _ = if m = m then 1 else 0 := by
            rw [intervalIntegral.integral_const_mul]
            rw [intervalIntegral.integral_sub hconst_int hcos_int]
            -- The zero-frequency term is constant, while the positive doubled frequency vanishes.
            rw [hcos_sum_zero, intervalIntegral.integral_const]
            simp [Real.pi_ne_zero]
  · have hmn_int : (m : ℤ) ≠ (n : ℤ) := by
      exact_mod_cast hmn
    let a : ℤ := (m : ℤ) + 1
    let b : ℤ := (n : ℤ) + 1
    have hsub_ne : a - b ≠ 0 := by
      apply sub_ne_zero.mpr
      intro hEq
      apply hmn_int
      simpa [a, b] using hEq
    have hm_pos : 0 < a := by
      dsimp [a]
      exact_mod_cast Nat.succ_pos m
    have hn_pos : 0 < b := by
      dsimp [b]
      exact_mod_cast Nat.succ_pos n
    have hsum_ne : a + b ≠ 0 := by
      linarith
    have hcos_sub_int : IntervalIntegrable (fun θ : ℝ ↦ Real.cos ((a - b) * θ)) volume 0 π := by
      apply Continuous.intervalIntegrable
      fun_prop
    have hcos_sum_int : IntervalIntegrable (fun θ : ℝ ↦ Real.cos ((a + b) * θ)) volume 0 π := by
      apply Continuous.intervalIntegrable
      fun_prop
    have hcos_sub_zero : ∫ θ in 0..π, Real.cos ((↑a - ↑b) * θ) = 0 := by
      simpa [Int.cast_sub] using integral_cos_int_mul_eq_zero (k := a - b) hsub_ne
    have hcos_sum_zero : ∫ θ in 0..π, Real.cos ((↑a + ↑b) * θ) = 0 := by
      simpa [Int.cast_add] using integral_cos_int_mul_eq_zero (k := a + b) hsum_ne
    -- Off the diagonal, both cosine frequencies are nonzero and therefore integrate to zero.
    calc
      ∫ θ in 0..π, (2 / π) * sin ((((m : ℤ) + 1 : ℤ)) * θ) * sin ((((n : ℤ) + 1 : ℤ)) * θ) =
          ∫ θ in 0..π, (1 / π) *
            (Real.cos ((a - b) * θ) - Real.cos ((a + b) * θ)) := by
            refine integral_congr ?_
            intro θ hθ
            simpa [a, b] using twoDivPi_mul_sin_int_mul_sin_int a b θ
      _ = if m = n then 1 else 0 := by
            rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_sub hcos_sub_int hcos_sum_int, hcos_sub_zero, hcos_sum_zero]
            simp [hmn]

end intervalIntegral

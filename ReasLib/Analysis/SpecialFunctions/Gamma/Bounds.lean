/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Uniform bounds for the Gamma function

Convexity between 1 and n + 1 and a single application of the functional
equation bound the whole half-strip 0 ≤ Re z ≤ n by n! / ‖z‖. This also
gives a growth bound for both Gamma factors with an explicit constant.
-/

public section
noncomputable section

open Set MeasureTheory

theorem Real.Gamma_le_factorial {x : ℝ} {n : ℕ} (hx : 1 ≤ x) (hn : x ≤ n + 1) :
    Real.Gamma x ≤ n.factorial := by
  have h : x ∈ segment ℝ 1 (n + 1 : ℝ) := by
    rw [segment_eq_Icc (hx.trans hn)]
    exact ⟨hx, hn⟩
  have h₁ : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  simpa only [Real.Gamma_one, Real.Gamma_nat_eq_factorial, max_eq_right h₁] using
    Real.convexOn_Gamma.le_on_segment (mem_Ioi.mpr zero_lt_one)
      (mem_Ioi.mpr (zero_lt_one.trans_le (hx.trans hn))) h

namespace Complex

theorem norm_Gamma_le_Gamma_re {z : ℂ} (hz : 0 < z.re) :
    ‖Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Gamma_eq_integral hz, Real.Gamma_eq_integral hz]
  apply (norm_integral_le_integral_norm _).trans
  apply le_of_eq
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp [norm_exp, norm_cpow_eq_rpow_re_of_pos (mem_Ioi.mp ht)]

/-- One shift handles the imaginary axis, including the totalized value at zero. -/
theorem norm_Gamma_le_factorial_div {z : ℂ} {n : ℕ} (hz : 0 ≤ z.re) (hn : z.re ≤ n) :
    ‖Gamma z‖ ≤ n.factorial / ‖z‖ := by
  by_cases h : z = 0
  · simp [h]
  rw [le_div_iff₀ (norm_pos_iff.mpr h), mul_comm, ← norm_mul, ← Gamma_add_one z h]
  have h₁ : 1 ≤ (z + 1).re := by simpa using hz
  refine (norm_Gamma_le_Gamma_re (zero_lt_one.trans_le h₁)).trans
    (Real.Gamma_le_factorial h₁ ?_)
  simpa using hn

theorem norm_Gamma_le_one_div {z : ℂ} (hz : 0 ≤ z.re) (hz' : z.re ≤ 1) :
    ‖Gamma z‖ ≤ 1 / ‖z‖ := by
  simpa using norm_Gamma_le_factorial_div (n := 1) hz (by simpa)

/-- On the entire closed right half-plane the growth depends exponentially
only on the real part and decays at least inversely in the modulus. -/
theorem norm_Gamma_le_exp_div_norm {z : ℂ} (hz : 0 ≤ z.re) :
    ‖Gamma z‖ ≤ Real.exp ((1 + z.re) * Real.log (1 + z.re)) / ‖z‖ := by
  let n := ⌈z.re⌉₊
  have hn : (n : ℝ) ≤ 1 + z.re := by rw [add_comm]; exact (Nat.ceil_lt_add_one hz).le
  refine (norm_Gamma_le_factorial_div hz (Nat.le_ceil z.re)).trans
    (div_le_div_of_nonneg_right ?_ (norm_nonneg _))
  calc
    (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    _ ≤ (1 + z.re) ^ n := by gcongr
    _ = Real.exp (n * Real.log (1 + z.re)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    _ ≤ _ := by gcongr; exact Real.log_nonneg (by linarith)

/-- A common radius can be used for a whole family of arguments. -/
theorem norm_Gamma_le_exp {z : ℂ} {R : ℝ} (hz : 0 ≤ z.re)
    (hn : 1 ≤ ‖z‖) (hr : ‖z‖ ≤ R) :
    ‖Gamma z‖ ≤ Real.exp ((1 + R) * Real.log (1 + R)) := by
  refine (norm_Gamma_le_exp_div_norm hz).trans
    ((div_le_self (Real.exp_pos _).le hn).trans ?_)
  have h := (re_le_norm z).trans hr
  have hl := Real.log_nonneg (show 1 ≤ 1 + z.re by linarith)
  gcongr; linarith

theorem norm_Gammaℝ_le_exp {z : ℂ} {R : ℝ} (hz : 0 ≤ z.re)
    (hn : 2 ≤ ‖z‖) (hr : ‖z‖ ≤ R) :
    ‖Gammaℝ z‖ ≤ Real.exp ((1 + R) * Real.log (1 + R)) := by
  rw [Gammaℝ_def, norm_mul]
  have hπ : ‖(Real.pi : ℂ) ^ (-z / 2)‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos, div_ofNat_re, neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by linarith)
  refine (mul_le_of_le_one_left (norm_nonneg _) hπ).trans (norm_Gamma_le_exp ?_ ?_ ?_)
  · rw [div_ofNat_re]; positivity
  · rw [norm_div, norm_ofNat]; linarith
  · rw [norm_div, norm_ofNat]; linarith

end Complex

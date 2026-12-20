/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.Analysis.Real.Pi.Bounds
import ReasLib.NumberTheory.Harmonic.EulerMascheroniBounds

/-!
## Special values of the completed Riemann zeta function

This file records elementary special values used by applications of the completed zeta function,
including the value at `2` and the functional-equation relation `Λ₀(0) = Λ₀(1)`.  The explicit
Euler-Mascheroni formula for `Λ₀(1)` is in `Mathlib/NumberTheory/Harmonic/ZetaAsymp.lean`.

## References

* [titchmarsh1986] and [edwards1974] for completed-zeta special values and the functional equation
-/

@[expose] public section

open Complex Set

open scoped BigOperators

/-- Identification of the real p-series with its complex zeta value. -/
theorem riemannZeta.natCast_eq_ofReal_tsum {k : ℕ} (hk : 1 < k) :
    riemannZeta k = ↑(∑' n : ℕ, 1 / ((n : ℝ) + 1)^k) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hk), Complex.ofReal_tsum]
  simp only [ofReal_div, ofReal_one, ofReal_pow, ofReal_add, ofReal_natCast, cpow_natCast]

/-- The constant in the first symmetric sum over zeta zeros. The short
logarithm series is evaluated near one, using `π/3`. -/
theorem riemannZeta.zeroMass_bounds :
    2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) ∈ Set.Ioo 0.04619 0.0462 := by
  have hl := Real.abs_log_sub_add_sum_range_le (x := -0.0471975) (by norm_num) 5
  have hu := Real.abs_log_sub_add_sum_range_le (x := -0.0471976) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at hl hu
  have hp : 1.0471975 < Real.pi / 3 := by linarith [Real.pi_gt_d20]
  have hq : Real.pi / 3 < 1.0471976 := by linarith [Real.pi_lt_d20]
  have h₁ := Real.log_lt_log (by norm_num) hp
  have h₂ := Real.log_lt_log (by positivity) hq
  rw [Real.log_mul (by norm_num) Real.pi_ne_zero, Real.log_four_eq]
  rw [Real.log_div Real.pi_ne_zero (by norm_num)] at h₁ h₂
  have hγ := Real.eulerMascheroniConstant_mem_Icc
  constructor
  · linarith [(abs_le.mp hu).2, hγ.1, Real.log_two_lt_d9, Real.log_three_lt_d9]
  · linarith [(abs_le.mp hl).1, hγ.2, Real.log_two_gt_d9, Real.log_three_gt_d9]

theorem completedRiemannZeta_two :
    completedRiemannZeta (2 : ℂ) = (Real.pi : ℂ) / 6 := by
  have h := riemannZeta_def_of_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [riemannZeta_two, Gammaℝ_def, neg_div, div_self two_ne_zero, Gamma_one, mul_one,
    Complex.cpow_neg, Complex.cpow_one, div_inv_eq_mul] at h
  apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [← h]
  ring

theorem completedRiemannZeta₀_two :
    completedRiemannZeta₀ (2 : ℂ) = ((Real.pi : ℂ) - 3) / 6 := by
  have h := completedRiemannZeta_eq (2 : ℂ)
  rw [completedRiemannZeta_two] at h
  linear_combination -h

theorem completedRiemannZeta₀_zero_eq_one :
    completedRiemannZeta₀ (0 : ℂ) = completedRiemannZeta₀ (1 : ℂ) := by
  simpa using (completedRiemannZeta₀_one_sub (0 : ℂ)).symm

theorem completedRiemannZeta₀_one_ne_zero : completedRiemannZeta₀ (1 : ℂ) ≠ 0 := by
  have hp : 0 < (Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) / 2 + 1 := by
    linarith [riemannZeta.zeroMass_bounds.1]
  rw [completedRiemannZeta₀_one]
  simpa [Complex.ofReal_log (by positivity : (0 : ℝ) ≤ 4 * Real.pi), sub_eq_add_neg,
    add_assoc, add_left_comm, add_comm] using Complex.ofReal_ne_zero.mpr hp.ne'

theorem completedRiemannZeta₀_zero_ne_zero : completedRiemannZeta₀ (0 : ℂ) ≠ 0 :=
  completedRiemannZeta₀_zero_eq_one.symm ▸ completedRiemannZeta₀_one_ne_zero

theorem completedRiemannZeta₀_nontrivial : ∃ z : ℂ, completedRiemannZeta₀ z ≠ 0 :=
  ⟨1, completedRiemannZeta₀_one_ne_zero⟩

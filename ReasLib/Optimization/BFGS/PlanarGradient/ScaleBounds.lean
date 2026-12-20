/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Perturbation bounds for the planar recurrence

A power bound on the signed tangential perturbation gives two bounds after rescaling
by the ratio of the next radius to the current one. If the auxiliary scale is
nonnegative, less than one, and at most twice the next radius, the rescaled
perturbation is bounded by both a power of the next radius and a linear allowance
in that radius.

## References

* Benqi Liu, Chenyi Li, and Zaiwen Wen,
  *The Minimum Q-Order of BFGS with Exact Line Search Is One* (2026).
-/

public section

namespace PlanarGradient

/-- The perturbation and coefficient caps bound the scaled ratio
`|δ| * rNext / rCurrent` by both the next-radius power and the linear budget. -/
theorem cancellationScale_le_min (j : ℕ) (η c T rCurrent rNext δ : ℝ)
    (hCurrent : 0 < rCurrent) (hNext : 0 < rNext) (hTnonneg : 0 ≤ T)
    (hTnext : T ≤ 2 * rNext) (hTlt : T < 1)
    (hδ : |δ| ≤ c * rCurrent * T ^ (j + 3)) (hc : 0 ≤ c)
    (hcBound : c ≤ min (((2 : ℝ) ^ (j + 3))⁻¹) ((4 / 9 : ℝ) * η)) :
    |δ| * rNext / rCurrent ≤
      min (rNext ^ (j + 4)) ((4 / 9 : ℝ) * η * rNext) := by
  -- Cancel the current positive radius, leaving the coefficient-power expression.
  have hScaled := mul_le_mul_of_nonneg_right hδ hNext.le
  have hCore : |δ| * rNext / rCurrent ≤ c * T ^ (j + 3) * rNext := by
    rw [div_le_iff₀ hCurrent]
    calc
      |δ| * rNext ≤ (c * rCurrent * T ^ (j + 3)) * rNext := hScaled
      _ = (c * T ^ (j + 3) * rNext) * rCurrent := by ring
  have hcPower : c ≤ ((2 : ℝ) ^ (j + 3))⁻¹ :=
    hcBound.trans (min_le_left _ _)
  have hcBudget : c ≤ (4 / 9 : ℝ) * η :=
    hcBound.trans (min_le_right _ _)
  have hTPower : T ^ (j + 3) ≤ (2 * rNext) ^ (j + 3) :=
    pow_le_pow_left₀ hTnonneg hTnext _
  have hTOne : T ^ (j + 3) ≤ 1 := pow_le_one₀ hTnonneg hTlt.le
  -- The inverse dyadic bound cancels the power of two in the radius comparison.
  have hTwo : (2 : ℝ) ≠ 0 := by norm_num
  have hTwoNonneg : (0 : ℝ) ≤ 2 := by norm_num
  have hPowerNormalization :
      ((2 : ℝ) ^ (j + 3))⁻¹ * (2 * rNext) ^ (j + 3) * rNext =
        rNext ^ (j + 4) := by
    rw [mul_pow, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hTwo), one_mul, ← pow_succ]
  have hPowerBranch : c * T ^ (j + 3) * rNext ≤ rNext ^ (j + 4) := by
    calc
      c * T ^ (j + 3) * rNext ≤
          ((2 : ℝ) ^ (j + 3))⁻¹ * T ^ (j + 3) * rNext :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcPower (pow_nonneg hTnonneg _)) hNext.le
      _ ≤ ((2 : ℝ) ^ (j + 3))⁻¹ * (2 * rNext) ^ (j + 3) * rNext :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hTPower (inv_nonneg.mpr (pow_nonneg hTwoNonneg _)))
          hNext.le
      _ = rNext ^ (j + 4) := hPowerNormalization
  -- The second coefficient bound and `T < 1` give the summability-budget branch.
  have hBudgetBranch :
      c * T ^ (j + 3) * rNext ≤ (4 / 9 : ℝ) * η * rNext := by
    apply mul_le_mul_of_nonneg_right _ hNext.le
    calc
      c * T ^ (j + 3) ≤ c * 1 := mul_le_mul_of_nonneg_left hTOne hc
      _ = c := mul_one c
      _ ≤ (4 / 9 : ℝ) * η := hcBudget
  exact le_min (hCore.trans hPowerBranch) (hCore.trans hBudgetBranch)

end PlanarGradient

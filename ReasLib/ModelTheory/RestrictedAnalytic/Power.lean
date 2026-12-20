/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.ModelTheory.RestrictedAnalytic
public import Mathlib.Analysis.Analytic.Binomial

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Real powers as restricted analytic functions

For every real exponent `r`, a unary symbol in the restricted analytic language
evaluates to `x ^ r` on `[1, 2]` when fed the affine coordinate `2 * x - 3`.
This coordinate ranges over `[-1, 1]`. In that coordinate, the binomial series
for `(1 + t / 3) ^ r`, multiplied by `(3 / 2) ^ r`, has radius of convergence
greater than one.
-/

@[expose] public section

open FirstOrder
open FirstOrder.Language
open scoped ENNReal

namespace RestrictedAnalytic

/-- The affine power chart uses the binomial expansion at a
contracted input, so the analytic symbol is defined by a series of radius greater than one. -/
lemma exists_powerSymbol (exponent : ℝ) :
    ∃ symbol : Symbol 1, ∀ coordinate ∈ Set.Icc (1 : ℝ) 2,
      Structure.funMap (L := language) (.analytic symbol) (fun _ ↦ 2 * coordinate - 3) =
        coordinate ^ exponent := by
  let contract : (Fin 1 → ℝ) →L[ℝ] ℝ := (1 / 3 : ℝ) • ContinuousLinearMap.proj 0
  -- Norm control on the linear substitution enlarges the original unit radius.
  have contract_apply (point : Fin 1 → ℝ) : contract point = (1 / 3 : ℝ) * point 0 :=
    smul_apply _ _ _
  have thirdNonneg : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have contract_bound : ‖contract‖ ≤ (1 / 3 : ℝ) := by
    refine contract.opNorm_le_bound thirdNonneg fun point ↦ ?_
    rw [contract_apply, norm_mul, Real.norm_of_nonneg thirdNonneg]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm point 0) thirdNonneg
  have thirdLtOne : (1 / 3 : ℝ) < 1 := by norm_num
  have contract_enorm : ‖contract‖ₑ < 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact contract_bound.trans_lt thirdLtOne
  have radius_large : 1 < (1 : ℝ≥0∞) / ‖contract‖ₑ := by
    have oneNonzero : (1 : ℝ≥0∞) ≠ 0 := one_ne_zero
    have oneFinite : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
    refine (ENNReal.lt_div_iff_mul_lt (Or.inr oneFinite) (Or.inr oneNonzero)).2 ?_
    simpa only [one_mul] using contract_enorm
  have expand : HasFPowerSeriesOnBall (fun value : ℝ ↦ (1 + value) ^ exponent)
      (binomialSeries ℝ exponent) (contract 0) 1 := by
    rw [map_zero]
    exact Real.one_add_rpow_hasFPowerSeriesOnBall_zero
  obtain ⟨symbol, evaluate⟩ := exists_symbol_of_hasFPowerSeriesOnBall
    (expand.compContinuousLinearMap.const_smul (c := (3 / 2 : ℝ) ^ exponent)) radius_large
  -- The chart point lies in the closed cube, and the binomial base is positive.
  refine ⟨symbol, fun coordinate bounds ↦ ?_⟩
  have inside : (fun _ ↦ 2 * coordinate - 3) ∈ cube 1 := by
    refine mem_cube_iff.mpr fun _ ↦ ⟨?_, ?_⟩
    · linarith [bounds.1]
    · linarith [bounds.2]
  rw [funMap_analytic_of_mem _ _ inside, evaluate]
  simp only [Pi.smul_apply, Function.comp_apply, contract_apply, smul_eq_mul]
  have base : 1 + 1 / 3 * (2 * coordinate - 3) = (2 / 3 : ℝ) * coordinate := by ring
  have threeHalvesNonneg : (0 : ℝ) ≤ 3 / 2 := by norm_num
  have twoThirdsNonneg : (0 : ℝ) ≤ 2 / 3 := by norm_num
  rw [base, ← Real.mul_rpow threeHalvesNonneg
    (mul_nonneg twoThirdsNonneg (zero_le_one.trans bounds.1))]
  congr 1
  ring

end RestrictedAnalytic

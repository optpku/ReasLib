/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.NNReal.Defs
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Stochastic residual complexity constants

The average squared gradient-error and primal-step bounds have constants
`2 * σ ^ 2 + D₀ / D₁` and `2 * D₁ * σ ^ 2 + 2 * D₀`, respectively. Twice
their sum times the residual comparison coefficient gives the complexity
constant `C`. The iteration budget rounds `C * ε⁻²` up and adds two to ensure
a nonempty output range. For fixed `C`, this budget is `O(ε⁻²)` as the
tolerance approaches zero from above.
-/

public section

open scoped NNReal

namespace LALM.StochasticComplexity

/-- The stochastic average-gradient-error constant `2 * σ ^ 2 + D₀ / D₁`, where `σ`
is the oracle noise bound, `D₀` is the initial step bound, and `D₁` is the error step weight. -/
@[expose] noncomputable def errorAverageConstant (σ : ℝ≥0) (D₀ D₁ : ℝ) : ℝ :=
  2 * (σ : ℝ) ^ 2 + D₀ / D₁

/-- The average-gradient-error constant is twice the squared noise bound plus `D₀ / D₁`. -/
theorem errorAverageConstant_def (σ : ℝ≥0) (D₀ D₁ : ℝ) :
    errorAverageConstant σ D₀ D₁ = 2 * (σ : ℝ) ^ 2 + D₀ / D₁ := rfl

/-- The stochastic average-primal-step constant `2 * D₁ * σ ^ 2 + 2 * D₀` from noise
bound `σ`, initial step bound `D₀`, and error step weight `D₁`. -/
@[expose] noncomputable def stepAverageConstant (σ : ℝ≥0) (D₀ D₁ : ℝ) : ℝ :=
  2 * D₁ * (σ : ℝ) ^ 2 + 2 * D₀

/-- The average-primal-step constant is twice the sum of the weighted squared noise bound
`D₁ * σ ^ 2` and the initial step bound `D₀`. -/
theorem stepAverageConstant_def (σ : ℝ≥0) (D₀ D₁ : ℝ) :
    stepAverageConstant σ D₀ D₁ = 2 * D₁ * (σ : ℝ) ^ 2 + 2 * D₀ := rfl

/-- The direct stochastic residual-complexity constant `2 * C_R * (Aₚ + Aₑ)`, where
`C_R` is the residual comparison coefficient and `Aₚ` and `Aₑ` are the primal-step and
gradient-error average constants from `σ`, `D₀`, and `D₁`. -/
@[expose] noncomputable def complexityConstant (C_R : ℝ) (σ : ℝ≥0) (D₀ D₁ : ℝ) : ℝ :=
  2 * C_R * (stepAverageConstant σ D₀ D₁ + errorAverageConstant σ D₀ D₁)

/-- The direct stochastic residual-complexity constant is `2 * C_R` times the sum of the
average-primal-step and average-gradient-error constants. -/
theorem complexityConstant_def (C_R : ℝ) (σ : ℝ≥0) (D₀ D₁ : ℝ) :
    complexityConstant C_R σ D₀ D₁ =
      2 * C_R * (stepAverageConstant σ D₀ D₁ + errorAverageConstant σ D₀ D₁) := rfl

/-- The stochastic iteration budget for complexity coefficient `C` and tolerance `ε` is
the natural ceiling of the residual threshold `C * (ε : ℝ)⁻¹ ^ 2` plus two, ensuring a
nonempty uniform output range. -/
@[expose] noncomputable def iterationBudget (C : ℝ) (ε : ℝ≥0) : ℕ :=
  Nat.ceil (C * (ε : ℝ)⁻¹ ^ 2) + 2

/-- The stochastic iteration budget is the natural ceiling of the exact residual threshold,
with two additional iterations to ensure a nonempty uniform output range. -/
theorem iterationBudget_def (C : ℝ) (ε : ℝ≥0) :
    iterationBudget C ε = Nat.ceil (C * (ε : ℝ)⁻¹ ^ 2) + 2 := rfl

/-- The stochastic iteration budget is at least two, and its real value minus one bounds the
exact residual threshold `C * (ε : ℝ)⁻¹ ^ 2` from above. -/
theorem iterationBudget_spec (C : ℝ) (ε : ℝ≥0) :
    2 ≤ iterationBudget C ε ∧
      C * (ε : ℝ)⁻¹ ^ 2 ≤ (iterationBudget C ε : ℝ) - 1 := by
  rw [iterationBudget_def]
  constructor
  · omega
  · have hceil := Nat.le_ceil (C * (ε : ℝ)⁻¹ ^ 2)
    norm_num at hceil ⊢
    linarith

/-- A natural ceiling of a fixed multiple of `ε⁻²`,
with fixed additive overhead, is `O(ε⁻²)` as `ε → 0⁺`. -/
theorem iterationBudget_isBigO (C : ℝ) :
    (fun ε : ℝ≥0 ↦ (iterationBudget C ε : ℝ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  simp only [iterationBudget_def]
  -- Restrict to `0 < ε < 1`, where the comparison function dominates constants.
  refine Asymptotics.IsBigO.of_bound (|C| + 3) ?_
  have hzeroLtOne : (0 : ℝ≥0) < 1 := by norm_num
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds hzeroLtOne)] with ε hεpos hεone
  have hεreal : 0 < (ε : ℝ) := by
    exact_mod_cast hεpos
  have hεrealOne : (ε : ℝ) ≤ 1 := by
    exact_mod_cast hεone.le
  have hinverse : 1 ≤ (ε : ℝ)⁻¹ := (one_le_inv₀ hεreal).2 hεrealOne
  have hinverseSq : 1 ≤ (ε : ℝ)⁻¹ ^ 2 := by
    nlinarith
  have hinverseSqNonneg : 0 ≤ (ε : ℝ)⁻¹ ^ 2 := sq_nonneg _
  -- Split on the sign of the fixed coefficient because `Nat.ceil` truncates negatives.
  by_cases hC : 0 ≤ C
  · have hargument : 0 ≤ C * (ε : ℝ)⁻¹ ^ 2 :=
      mul_nonneg hC hinverseSqNonneg
    have hceiling := Nat.ceil_lt_add_one hargument
    rw [Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_ofNat,
      Real.norm_eq_abs, abs_of_nonneg hinverseSqNonneg, abs_of_nonneg hC]
    have hcoefficient : 0 ≤ C + 3 := by positivity
    nlinarith [mul_nonneg hcoefficient (sub_nonneg.mpr hinverseSq)]
  · have hargument : C * (ε : ℝ)⁻¹ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC) hinverseSqNonneg
    have hceiling : Nat.ceil (C * (ε : ℝ)⁻¹ ^ 2) = 0 :=
      Nat.ceil_eq_zero.mpr hargument
    have htwo : (0 : ℝ) ≤ 2 := by norm_num
    rw [hceiling, Nat.zero_add, Nat.cast_ofNat, Real.norm_eq_abs,
      abs_of_nonneg htwo, Real.norm_eq_abs, abs_of_nonneg hinverseSqNonneg]
    have hcoefficient : 0 ≤ |C| + 3 := by positivity
    calc
      (2 : ℝ) ≤ |C| + 3 := by linarith [abs_nonneg C]
      _ = (|C| + 3) * 1 := (mul_one _).symm
      _ ≤ (|C| + 3) * (ε : ℝ)⁻¹ ^ 2 :=
        mul_le_mul_of_nonneg_left hinverseSq hcoefficient

end LALM.StochasticComplexity

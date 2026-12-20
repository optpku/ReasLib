/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionRun
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionStochasticConstants
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Residual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Iteration budgets for corrected LALM

The deterministic residual-complexity constant multiplies the residual comparison
constant by a sum of the squared step radius and a scaled initial Lyapunov gap.
The deterministic and direct stochastic budgets both round up the corresponding
complexity constant times the inverse squared tolerance and add two iterations.

The safeguarded budget first divides the stochastic threshold by
`1 - confidence`. For positive tolerance and confidence in `(0, 1)`, the
stochastic threshold is at most the budget minus one times this success factor.
-/

public section

open MeasureTheory
open scoped NNReal

namespace LALM.Correction

universe u

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}

/-- The corrected deterministic residual-complexity coefficient combines the
residual comparison and the Lyapunov gap at index one. -/
@[expose] noncomputable def deterministicComplexityConstant
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀) : ℝ :=
  LALM.Residual.deterministicComplexityConstant
    (LALM.Residual.comparisonConstant
      (primalComparisonConstant h params.delta params.beta params.rho params.multiplierBound)
      (multiplierPrimalConstant h params.delta params.beta params.rho
        params.multiplierBound) params.rho)
    params.delta (run.lyapunov h params 1 - lyapunovLowerBound h params) params.beta

/-- The corrected deterministic coefficient is the residual comparison constant
times the sum of the squared radius and the scaled Lyapunov gap. -/
theorem deterministicComplexityConstant_def
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀) :
    deterministicComplexityConstant h params run =
      Residual.comparisonConstant
          (primalComparisonConstant h params.delta params.beta params.rho params.multiplierBound)
          (multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound) params.rho *
        (params.delta ^ 2 +
          8 * (run.lyapunov h params 1 - lyapunovLowerBound h params) /
            params.beta) := by
  -- Expose the residual comparison and Lyapunov-gap factors.
  rfl

/-- The corrected deterministic iteration budget at tolerance `ε`. -/
@[expose] noncomputable def deterministicIterationBudget
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀) (ε : ℝ≥0) : ℕ :=
  StochasticComplexity.iterationBudget (deterministicComplexityConstant h params run) ε

/-- The corrected deterministic budget is the ceiling of the residual threshold
plus two initial iterations. -/
theorem deterministicIterationBudget_def
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀) (ε : ℝ≥0) :
    deterministicIterationBudget h params run ε =
      Nat.ceil (deterministicComplexityConstant h params run * (ε : ℝ)⁻¹ ^ 2) + 2 := by
  exact StochasticComplexity.iterationBudget_def _ _

/-- The corrected direct stochastic iteration budget at tolerance `ε`. -/
@[expose] noncomputable def stochasticIterationBudget
    {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : Parameters h x₀ multiplier₀) (ε : ℝ≥0) : ℕ :=
  StochasticComplexity.iterationBudget (stochasticComplexityConstant h oracle params) ε

/-- The corrected stochastic budget is the ceiling of its residual threshold
plus two initial iterations. -/
theorem stochasticIterationBudget_def
    {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : Parameters h x₀ multiplier₀) (ε : ℝ≥0) :
    stochasticIterationBudget h oracle params ε =
      Nat.ceil (stochasticComplexityConstant h oracle params * (ε : ℝ)⁻¹ ^ 2) + 2 := by
  exact StochasticComplexity.iterationBudget_def _ _

/-- The corrected safeguarded iteration budget adjusts the stochastic threshold
by the restart success probability `1 - confidence`. -/
@[expose] noncomputable def safeguardedIterationBudget
    {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : Parameters h x₀ multiplier₀) (confidence : ℝ) (ε : ℝ≥0) : ℕ :=
  Nat.ceil (stochasticComplexityConstant h oracle params * (ε : ℝ)⁻¹ ^ 2 /
    (1 - confidence)) + 2

/-- The corrected safeguarded budget is the ceiling of the
confidence-adjusted residual threshold plus two initial iterations. -/
theorem safeguardedIterationBudget_def
    {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : Parameters h x₀ multiplier₀) (confidence : ℝ) (ε : ℝ≥0) :
    safeguardedIterationBudget h oracle params confidence ε =
      Nat.ceil (stochasticComplexityConstant h oracle params * (ε : ℝ)⁻¹ ^ 2 /
        (1 - confidence)) + 2 := by
  -- Expose the confidence-adjusted ceiling budget.
  rfl

/-- The corrected safeguarded budget always contains at least two iterations. -/
theorem safeguardedIterationBudget_ge_two
    {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : Parameters h x₀ multiplier₀) (confidence : ℝ) (ε : ℝ≥0) :
    2 ≤ safeguardedIterationBudget h oracle params confidence ε := by
  -- The explicit two-iteration overhead gives the lower bound.
  rw [safeguardedIterationBudget_def]
  omega

/-- The corrected safeguarded budget satisfies the confidence-adjusted
iteration threshold used by the restart guarantee. -/
theorem safeguardedIterationBudget_threshold
    {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : Parameters h x₀ multiplier₀)
    (confidence : ℝ) (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1) (ε : ℝ≥0) (ε_pos : 0 < ε) :
    stochasticComplexityConstant h oracle params * ε⁻¹ ^ 2 ≤
      (1 - confidence) *
        ((safeguardedIterationBudget h oracle params confidence ε : ℝ) - 1) := by
  have hsuccess : 0 < 1 - confidence := sub_pos.mpr confidence_lt_one
  let threshold := stochasticComplexityConstant h oracle params * (ε : ℝ)⁻¹ ^ 2
  have hceil := Nat.le_ceil (threshold / (1 - confidence))
  have hbudget : (Nat.ceil (threshold / (1 - confidence)) : ℝ) ≤
      (safeguardedIterationBudget h oracle params confidence ε : ℝ) - 1 := by
    rw [safeguardedIterationBudget_def]
    change (Nat.ceil (threshold / (1 - confidence)) : ℝ) ≤
      ((Nat.ceil (threshold / (1 - confidence)) + 2 : ℕ) : ℝ) - 1
    norm_num
    linarith
  change threshold ≤ _
  calc
    threshold ≤ (Nat.ceil (threshold / (1 - confidence)) : ℝ) * (1 - confidence) :=
      (div_le_iff₀ hsuccess).mp hceil
    _ = (1 - confidence) * (Nat.ceil (threshold / (1 - confidence)) : ℝ) := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hbudget hsuccess.le

end LALM.Correction

end

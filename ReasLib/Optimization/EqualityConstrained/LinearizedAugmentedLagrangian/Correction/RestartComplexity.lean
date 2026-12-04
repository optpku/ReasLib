/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.RestartCost
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StochasticWork
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.IterationBudget
public import ReasLib.Analysis.Asymptotics.NatCeil
import Mathlib.Tactic.NormNum

/-!
# Expected work of safeguarded corrected LALM restarts

At the confidence-adjusted horizon, the expected work is bounded using the cost
of one full attempt and the geometric factor `1 / (1 - confidence)`.

For fixed confidence in `(0, 1)` under the localization hypotheses, the expected
numbers of iterations, constraint and Jacobian evaluations, primal solves, and
correction solves are `O(ε⁻²)`. The expected number of stochastic-gradient
evaluations under the SPIDER schedule is `O(ε⁻³)` as the positive tolerance
tends to zero.
-/

public section

open Filter MeasureTheory Topology
open scoped BigOperators ENNReal InnerProductSpace LALM NNReal

namespace LALM.Correction

universe u v

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
namespace SafeguardedRestart

open StochasticRun.Localization

variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : Parameters h x₀ multiplier₀}

open SPIDER.Correction

omit [IsProbabilityMeasure ℙ] in
/-- An ENNReal expected-cost bound transfers a real
Big-O estimate from its nonnegative deterministic majorant. -/
private lemma expectedCost_isBigO_of_bound
    (cost : ℝ≥0 → Ω → ℕ∞) (bound rate : ℝ≥0 → ℝ)
    (hboundNonneg : ∀ ε, 0 ≤ bound ε)
    (hcost : ∀ ε, ∫⁻ omega, (cost ε omega : ℝ≥0∞) ∂ℙ ≤
      ENNReal.ofReal (bound ε))
    (hboundBigO : bound =O[nhdsWithin 0 (Set.Ioi 0)] rate) :
    (fun ε ↦ ENNReal.toReal
      (∫⁻ omega, (cost ε omega : ℝ≥0∞) ∂ℙ))
      =O[nhdsWithin 0 (Set.Ioi 0)] rate := by
  -- Convert the finite ENNReal majorant pointwise, then compose Big-O bounds.
  have hdomination :
      (fun ε ↦ ENNReal.toReal
        (∫⁻ omega, (cost ε omega : ℝ≥0∞) ∂ℙ))
        =O[nhdsWithin 0 (Set.Ioi 0)] bound :=
    Asymptotics.isBigO_of_le _ fun ε ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
        Real.norm_eq_abs, abs_of_nonneg (hboundNonneg ε)]
      exact ENNReal.toReal_le_of_le_ofReal (hboundNonneg ε) (hcost ε)
  exact hdomination.trans hboundBigO

/-- The confidence-adjusted corrected safeguarded
iteration horizon is `O(ε⁻²)`. -/
private lemma safeguardedIterationBudget_isBigO
    (confidence : ℝ) :
    (fun ε : ℝ≥0 ↦
      (safeguardedIterationBudget h oracle params confidence ε : ℝ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  -- Normalize division by the fixed positive success probability into the coefficient.
  simpa only [safeguardedIterationBudget_def, div_eq_mul_inv, mul_assoc,
    mul_left_comm, mul_comm] using
      Asymptotics.natCeil_mul_inv_sq_add_two_isBigO
        (stochasticComplexityConstant h oracle params / (1 - confidence))

/-- Expected corrected safeguarded iterations are
`O(ε⁻²)`. -/
theorem expectedTotalIterations_isBigO
    (confidence : ℝ) (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (restart : ∀ ε : ℝ≥0, SafeguardedRestart h oracle ℙ x₀ multiplier₀ params
      (safeguardedIterationBudget h oracle params confidence ε)
      (safeguardedIterationBudget_ge_two h oracle params confidence ε) X)
    (h_region : RegionCondition h oracle params confidence X) :
    (fun ε : ℝ≥0 ↦ ENNReal.toReal
      (∫⁻ omega, ((restart ε).totalIterations omega : ℝ≥0∞) ∂ℙ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  -- Multiply the quadratic horizon estimate by the fixed geometric factor.
  let budget : ℝ≥0 → ℝ := fun ε ↦
    (safeguardedIterationBudget h oracle params confidence ε : ℝ) /
      (1 - confidence)
  have honeMinus : 0 < 1 - confidence := sub_pos.mpr confidence_lt_one
  have hbudgetNonneg (ε : ℝ≥0) : 0 ≤ budget ε := by
    dsimp only [budget]
    exact div_nonneg (Nat.cast_nonneg _) honeMinus.le
  have hquadratic := safeguardedIterationBudget_isBigO
    (h := h) (oracle := oracle) (params := params) confidence
  have hbudgetBigO :
      budget =O[nhdsWithin 0 (Set.Ioi 0)]
        fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
    have hscaled := hquadratic.const_mul_left ((1 - confidence)⁻¹)
    simpa only [budget, div_eq_mul_inv, mul_comm] using hscaled
  refine expectedCost_isBigO_of_bound
    (fun ε ↦ (restart ε).totalIterations) budget
      (fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2) hbudgetNonneg ?_ hbudgetBigO
  intro ε
  exact expectedTotalIterations_le confidence confidence_pos confidence_lt_one
    hX initial_mem (restart ε) h_region

/-- One full corrected attempt at the safeguarded
horizon has `O(ε⁻³)` stochastic-gradient cost. -/
private lemma safeguardedAttemptGradientEvaluationCount_isBigO
    (confidence : ℝ)
    (run : ∀ ε : ℝ≥0, SPIDER.Correction.ScheduledRun h oracle ℙ x₀ multiplier₀
      params (safeguardedIterationBudget h oracle params confidence ε)) :
    (fun ε : ℝ≥0 ↦ ((run ε).gradientEvaluationCount
      (safeguardedIterationBudget h oracle params confidence ε) : ℝ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 3 := by
  apply StochasticRun.gradientEvaluationCount_isBigO_of_natCeil
    (stochasticComplexityConstant h oracle params / (1 - confidence))
    (safeguardedIterationBudget h oracle params confidence) _ run
  intro ε
  simp only [safeguardedIterationBudget_def, div_mul_eq_mul_div]

/-- The safeguarded expected stochastic-gradient count is
`O(ε⁻³)`. -/
theorem expectedGradientEvaluationCount_isBigO
    (confidence : ℝ) (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (restart : ∀ ε : ℝ≥0, SafeguardedRestart h oracle ℙ x₀ multiplier₀ params
      (safeguardedIterationBudget h oracle params confidence ε)
      (safeguardedIterationBudget_ge_two h oracle params confidence ε) X)
    (h_region : RegionCondition h oracle params confidence X) :
    (fun ε : ℝ≥0 ↦ ENNReal.toReal
      (∫⁻ ω, ((restart ε).gradientEvaluationCount ω : ℝ≥0∞) ∂ℙ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 3 := by
  -- Bound total work by expected attempts times one full corrected SPIDER schedule.
  let perAttempt : ℝ≥0 → ℕ := fun ε ↦
    ((restart ε).attempt 0).gradientEvaluationCount
      (safeguardedIterationBudget h oracle params confidence ε)
  let bound : ℝ≥0 → ℝ := fun ε ↦ (perAttempt ε : ℝ) / (1 - confidence)
  have honeMinus : 0 < 1 - confidence := sub_pos.mpr confidence_lt_one
  have hboundNonneg (ε : ℝ≥0) : 0 ≤ bound ε := by
    dsimp only [bound]
    exact div_nonneg (Nat.cast_nonneg _) honeMinus.le
  have hperAttempt := safeguardedAttemptGradientEvaluationCount_isBigO
    (h := h) (oracle := oracle) (params := params) confidence
      (fun ε ↦ (restart ε).attempt 0)
  have hboundBigO :
      bound =O[nhdsWithin 0 (Set.Ioi 0)]
        fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 3 := by
    have hscaled := hperAttempt.const_mul_left ((1 - confidence)⁻¹)
    simpa only [bound, perAttempt, div_eq_mul_inv, mul_comm] using hscaled
  refine expectedCost_isBigO_of_bound
    (fun ε ↦ (restart ε).gradientEvaluationCount) bound
      (fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 3) hboundNonneg ?_ hboundBigO
  intro ε
  simpa only [bound, perAttempt] using
    expectedCost_le_of_le_attemptCount_mul confidence confidence_pos confidence_lt_one hX initial_mem
      (restart ε) h_region (restart ε).gradientEvaluationCount (perAttempt ε)
        (restart ε).gradientEvaluationCount_le

omit [IsProbabilityMeasure ℙ] in
/-- Doubling an extended-natural cost commutes with
the real-valued expectation used in the complexity statements. -/
private lemma toReal_lintegral_two_mul_enat (cost : Ω → ℕ∞) :
    ENNReal.toReal (∫⁻ omega, ((2 : ℕ∞) * cost omega : ℝ≥0∞) ∂ℙ) =
      2 * ENNReal.toReal (∫⁻ omega, (cost omega : ℝ≥0∞) ∂ℙ) := by
  rw [lintegral_const_mul']
  · simp
  · norm_num

/-- The safeguarded expected deterministic constraint count
is `O(ε⁻²)`. -/
theorem expectedConstraintEvaluationCount_isBigO
    (confidence : ℝ) (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (restart : ∀ ε : ℝ≥0, SafeguardedRestart h oracle ℙ x₀ multiplier₀ params
      (safeguardedIterationBudget h oracle params confidence ε)
      (safeguardedIterationBudget_ge_two h oracle params confidence ε) X)
    (h_region : RegionCondition h oracle params confidence X) :
    (fun ε : ℝ≥0 ↦ ENNReal.toReal
      (∫⁻ ω, ((restart ε).constraintEvaluationCount ω : ℝ≥0∞) ∂ℙ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  -- Pull the two constraint evaluations per transition through expectation.
  have htotal :=
    expectedTotalIterations_isBigO confidence confidence_pos confidence_lt_one
      X hX initial_mem restart h_region
  have hscaled := htotal.const_mul_left (2 : ℝ)
  simpa only [constraintEvaluationCount_eq_two_mul_totalIterations,
    ENat.toENNReal_mul, ENat.toENNReal_coe, toReal_lintegral_two_mul_enat] using hscaled

/-- The safeguarded expected deterministic Jacobian count is
`O(ε⁻²)`. -/
theorem expectedJacobianEvaluationCount_isBigO
    (confidence : ℝ) (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (restart : ∀ ε : ℝ≥0, SafeguardedRestart h oracle ℙ x₀ multiplier₀ params
      (safeguardedIterationBudget h oracle params confidence ε)
      (safeguardedIterationBudget_ge_two h oracle params confidence ε) X)
    (h_region : RegionCondition h oracle params confidence X) :
    (fun ε : ℝ≥0 ↦ ENNReal.toReal
      (∫⁻ ω, ((restart ε).jacobianEvaluationCount ω : ℝ≥0∞) ∂ℙ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  -- Pull the two Jacobian evaluations per transition through expectation.
  have htotal :=
    expectedTotalIterations_isBigO confidence confidence_pos confidence_lt_one
      X hX initial_mem restart h_region
  have hscaled := htotal.const_mul_left (2 : ℝ)
  simpa only [jacobianEvaluationCount_eq_two_mul_totalIterations,
    ENat.toENNReal_mul, ENat.toENNReal_coe, toReal_lintegral_two_mul_enat] using hscaled

/-- The safeguarded expected primal-solve count is
`O(ε⁻²)`. -/
theorem expectedPrimalSolveCount_isBigO
    (confidence : ℝ) (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (restart : ∀ ε : ℝ≥0, SafeguardedRestart h oracle ℙ x₀ multiplier₀ params
      (safeguardedIterationBudget h oracle params confidence ε)
      (safeguardedIterationBudget_ge_two h oracle params confidence ε) X)
    (h_region : RegionCondition h oracle params confidence X) :
    (fun ε : ℝ≥0 ↦ ENNReal.toReal
      (∫⁻ ω, ((restart ε).primalSolveCount ω : ℝ≥0∞) ∂ℙ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  -- This counter is definitionally the executed-iteration counter.
  simpa only [primalSolveCount_eq_totalIterations] using
    expectedTotalIterations_isBigO confidence confidence_pos confidence_lt_one
      X hX initial_mem restart h_region

/-- The safeguarded expected correction-solve count is
`O(ε⁻²)`. -/
theorem expectedCorrectionSolveCount_isBigO
    (confidence : ℝ) (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (restart : ∀ ε : ℝ≥0, SafeguardedRestart h oracle ℙ x₀ multiplier₀ params
      (safeguardedIterationBudget h oracle params confidence ε)
      (safeguardedIterationBudget_ge_two h oracle params confidence ε) X)
    (h_region : RegionCondition h oracle params confidence X) :
    (fun ε : ℝ≥0 ↦ ENNReal.toReal
      (∫⁻ ω, ((restart ε).correctionSolveCount ω : ℝ≥0∞) ∂ℙ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  -- This counter is definitionally the executed-iteration counter.
  simpa only [correctionSolveCount_eq_totalIterations] using
    expectedTotalIterations_isBigO confidence confidence_pos confidence_lt_one
      X hX initial_mem restart h_region

end SafeguardedRestart

end LALM.Correction

end

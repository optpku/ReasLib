/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import ReasLib.Optimization.Algorithms.SPIDER.Schedule
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CanonicalStoppedRestart
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedRestartResidual
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticComplexity
import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedSchedule
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity of the canonical stopped restart

For a confidence parameter in `(0, 1)`, the independent restart terminates
almost surely and its expected attempt count is at most `1 / (1 - confidence)`.
The returned pair's squared KKT residual has mean bounded by the stochastic
complexity constant divided by `(1 - confidence) * (K - 1)`. Rounding up a
confidence-adjusted horizon gives a stochastic `ε`-KKT pair.

At fixed confidence, expected stochastic-gradient work is `O(ε⁻³)`.
Expected active transitions, constraint and Jacobian evaluations, exact
linear solves, and localization membership tests are each `O(ε⁻²)`.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace LALM.FiniteStopped.CanonicalStoppedRestart

open LALM.Correction (CanonicalStoppedRestartSampleSpace canonicalStoppedRestartMeasure)

universe u

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : LALM.Parameters h x₀ multiplier₀}

/-- The confidence-adjusted horizon is the natural ceiling of the stochastic
residual threshold divided by `1 - confidence`, plus two. -/
@[expose] noncomputable def iterationBudget
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀)
    (confidence : ℝ) (ε : ℝ≥0) : ℕ :=
  Nat.ceil
      (LALM.StochasticComplexity.complexityConstant
         (LALM.stochasticResidualConstant h params.delta params.beta params.rho
           params.multiplierBound)
         oracle.noiseLevel (LALM.Base.initialStepBound h params)
         (LALM.Base.errorStepConstant h params) *
        (ε : ℝ)⁻¹ ^ 2 / (1 - confidence)) +
    2

/-- The rounded confidence-adjusted horizon has at least two iterations. -/
theorem iterationBudget_ge_two
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀)
    (confidence : ℝ) (ε : ℝ≥0) :
    2 ≤ iterationBudget h oracle params confidence ε := by
  unfold iterationBudget
  omega

/-- For confidence less than one, the rounded horizon satisfies the scaled
residual threshold for a stochastic `ε`-KKT pair. -/
theorem iterationBudget_spec
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀)
    (confidence : ℝ) (confidence_lt_one : confidence < 1) (ε : ℝ≥0) :
    LALM.StochasticComplexity.complexityConstant
      (LALM.stochasticResidualConstant h params.delta params.beta params.rho
        params.multiplierBound)
      oracle.noiseLevel (LALM.Base.initialStepBound h params)
      (LALM.Base.errorStepConstant h params) *
        (ε : ℝ)⁻¹ ^ 2 ≤
      (1 - confidence) *
        ((iterationBudget h oracle params confidence ε : ℝ) - 1) := by
  let argument :=
    LALM.StochasticComplexity.complexityConstant
      (LALM.stochasticResidualConstant h params.delta params.beta params.rho
        params.multiplierBound)
      oracle.noiseLevel (LALM.Base.initialStepBound h params)
      (LALM.Base.errorStepConstant h params) *
      (ε : ℝ)⁻¹ ^ 2 / (1 - confidence)
  have hdenominator : 0 < 1 - confidence := sub_pos.mpr confidence_lt_one
  have hceil : argument ≤ (Nat.ceil argument : ℝ) := Nat.le_ceil argument
  have hscaled :
      LALM.StochasticComplexity.complexityConstant
        (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound)
        oracle.noiseLevel (LALM.Base.initialStepBound h params)
        (LALM.Base.errorStepConstant h params) *
          (ε : ℝ)⁻¹ ^ 2 ≤
        (1 - confidence) * (Nat.ceil argument : ℝ) := by
    have hscaled' := (div_le_iff₀ hdenominator).mp
      (show LALM.StochasticComplexity.complexityConstant
              (LALM.stochasticResidualConstant h params.delta params.beta params.rho
                params.multiplierBound)
              oracle.noiseLevel (LALM.Base.initialStepBound h params)
              (LALM.Base.errorStepConstant h params) *
          (ε : ℝ)⁻¹ ^ 2 / (1 - confidence) ≤
        (Nat.ceil argument : ℝ) by
        simpa only [argument] using hceil)
    simpa only [mul_comm] using hscaled'
  have hceilBudget : (Nat.ceil argument : ℝ) ≤
      (iterationBudget h oracle params confidence ε : ℝ) - 1 := by
    rw [iterationBudget]
    push_cast
    linarith
  exact hscaled.trans
    (mul_le_mul_of_nonneg_left hceilBudget hdenominator.le)

/-- At confidence in `(0, 1)`, equip every attempt of the canonical independent
finite stopped restart with its canonical analytic certificate. -/
@[expose] noncomputable def certifiedRestart
    (confidence : ℝ) (K : ℕ) (hK : 2 ≤ K)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : LALM.StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1) :
    CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (P := canonicalStoppedRestartMeasure ν K hK) (x₀ := x₀)
      (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X) :=
  CertifiedStoppedSafeguardedRestart.canonical
    (canonicalFiniteStoppedSafeguardedRestart confidence K hK X hX initial_mem h_region)
    confidence_pos confidence_lt_one

/-- The canonical independent finite stopped restart at the rounded
confidence-adjusted horizon. -/
@[expose] noncomputable def epsilonRestart
    (confidence : ℝ) (ε : ℝ≥0)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : LALM.StochasticRun.Localization.RegionCondition
      h oracle params confidence X) :
    StoppedSafeguardedRestart (h := h) (oracle := oracle)
      (P := canonicalStoppedRestartMeasure ν
        (iterationBudget h oracle params confidence ε)
        (iterationBudget_ge_two h oracle params confidence ε))
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence)
      (K := iterationBudget h oracle params confidence ε)
      (hK := iterationBudget_ge_two h oracle params confidence ε)
      (X := X) :=
  canonicalFiniteStoppedSafeguardedRestart confidence
    (iterationBudget h oracle params confidence ε)
    (iterationBudget_ge_two h oracle params confidence ε)
    X hX initial_mem h_region

/-- For confidence in `(0, 1)`, the canonical independent finite stopped restart
terminates almost surely. -/
theorem terminatesAE
    (confidence : ℝ) (K : ℕ) (hK : 2 ≤ K)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : LALM.StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1) :
    ∀ᵐ omega ∂canonicalStoppedRestartMeasure ν K hK,
      StoppedSafeguardedRestart.firstAccepted
        (canonicalFiniteStoppedSafeguardedRestart confidence K hK X hX initial_mem h_region) omega ≠ ⊤ := by
  exact (certifiedRestart confidence K hK X hX initial_mem h_region
    confidence_pos confidence_lt_one).terminatesAE
      confidence_pos confidence_lt_one

/-- For confidence in `(0, 1)`, the expected one-based attempt count of the
canonical finite stopped restart is at most `1 / (1 - confidence)`. -/
theorem expectedAttemptCount_le
    (confidence : ℝ) (K : ℕ) (hK : 2 ≤ K)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : LALM.StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1) :
    (∫⁻ omega,
      (StoppedSafeguardedRestart.attemptCount
        (canonicalFiniteStoppedSafeguardedRestart confidence K hK X hX initial_mem h_region) omega : ℝ≥0∞)
      ∂canonicalStoppedRestartMeasure ν K hK) ≤
      ENNReal.ofReal (1 / (1 - confidence)) := by
  exact (certifiedRestart confidence K hK X hX initial_mem h_region
    confidence_pos confidence_lt_one).expectedAttemptCount_le
      confidence_pos confidence_lt_one

/-- For confidence in `(0, 1)`, the returned pair has mean-square residual
at most the stochastic complexity constant divided by `(1 - confidence) * (K - 1)`. -/
theorem residualMeanSquare_le
    (confidence : ℝ) (K : ℕ) (hK : 2 ≤ K)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : LALM.StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1) :
    finiteStoppedResidualMeanSquare
        (canonicalFiniteStoppedSafeguardedRestart confidence K hK X hX initial_mem h_region) ≤
      ENNReal.ofReal
        (LALM.StochasticComplexity.complexityConstant
           (LALM.stochasticResidualConstant h params.delta params.beta params.rho
             params.multiplierBound)
           oracle.noiseLevel (LALM.Base.initialStepBound h params)
           (LALM.Base.errorStepConstant h params) /
          ((1 - confidence) * ((K : ℝ) - 1))) := by
  exact CertifiedStoppedSafeguardedRestart.finiteStoppedResidualMeanSquare_le_rate
    (canonicalFiniteStoppedSafeguardedRestart confidence K hK X hX initial_mem h_region)
    confidence_pos confidence_lt_one

/-- For confidence in `(0, 1)`, the expected stochastic-gradient count is at
most the SPIDER budget `⌈K/Q⌉ B + 2 K b` divided by `1 - confidence`. -/
theorem expectedGradientEvaluationCount_le
    (confidence : ℝ) (K : ℕ) (hK : 2 ≤ K)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : LALM.StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1) :
    (∫⁻ omega,
      (StoppedSafeguardedRestart.gradientEvaluationCount
        (canonicalFiniteStoppedSafeguardedRestart confidence K hK X hX initial_mem h_region) omega : ℝ≥0∞)
      ∂canonicalStoppedRestartMeasure ν K hK) ≤
      ENNReal.ofReal ((
        (((K ⌈/⌉ (SPIDER.refreshPeriod K : ℕ)) *
            (SPIDER.refreshBatchSize K : ℕ) +
          2 * K * (SPIDER.roundedInnerBatchSize (LALM.Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℕ) : ℕ) : ℝ)) /
        (1 - confidence)) := by
  exact (certifiedRestart confidence K hK X hX initial_mem h_region
    confidence_pos confidence_lt_one).expectedGradientEvaluationCount_le
      confidence_pos confidence_lt_one

/-- For confidence in `(0, 1)`, each of the constraint evaluation, Jacobian
evaluation, exact linear-system solve, and membership test counts has expectation
at most `K / (1 - confidence)`. -/
theorem expectedDeterministicCounts_le
    (confidence : ℝ) (K : ℕ) (hK : 2 ≤ K)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : LALM.StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1) :
    (∫⁻ omega,
      (StoppedSafeguardedRestart.constraintEvaluationCount
        (canonicalFiniteStoppedSafeguardedRestart confidence K hK X hX initial_mem h_region) omega : ℝ≥0∞)
      ∂canonicalStoppedRestartMeasure ν K hK) ≤
        ENNReal.ofReal ((K : ℝ) / (1 - confidence)) ∧
    (∫⁻ omega,
      (StoppedSafeguardedRestart.jacobianEvaluationCount
        (canonicalFiniteStoppedSafeguardedRestart confidence K hK X hX initial_mem h_region) omega : ℝ≥0∞)
      ∂canonicalStoppedRestartMeasure ν K hK) ≤
        ENNReal.ofReal ((K : ℝ) / (1 - confidence)) ∧
    (∫⁻ omega,
      (StoppedSafeguardedRestart.linearSystemSolveCount
        (canonicalFiniteStoppedSafeguardedRestart confidence K hK X hX initial_mem h_region) omega : ℝ≥0∞)
      ∂canonicalStoppedRestartMeasure ν K hK) ≤
        ENNReal.ofReal ((K : ℝ) / (1 - confidence)) ∧
    (∫⁻ omega,
      (StoppedSafeguardedRestart.membershipTestCount
        (canonicalFiniteStoppedSafeguardedRestart confidence K hK X hX initial_mem h_region) omega : ℝ≥0∞)
      ∂canonicalStoppedRestartMeasure ν K hK) ≤
        ENNReal.ofReal ((K : ℝ) / (1 - confidence)) := by
  let certified := certifiedRestart confidence K hK X hX initial_mem h_region
    confidence_pos confidence_lt_one
  exact ⟨certified.expectedConstraintEvaluationCount_le
      confidence_pos confidence_lt_one,
    certified.expectedJacobianEvaluationCount_le
      confidence_pos confidence_lt_one,
    certified.expectedLinearSystemSolveCount_le
      confidence_pos confidence_lt_one,
    certified.expectedMembershipTestCount_le
      confidence_pos confidence_lt_one⟩

/-- For confidence in `(0, 1)` and positive tolerance, the canonical finite
stopped restart returns a stochastic `ε`-KKT pair when the horizon satisfies
the scaled residual threshold. -/
theorem isApproximatePair_of_iterationBound
    (confidence : ℝ) (K : ℕ) (hK : 2 ≤ K)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : LALM.StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (ε : ℝ≥0) (ε_pos : 0 < ε)
    (h_iterations :
      LALM.StochasticComplexity.complexityConstant
        (LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound)
        oracle.noiseLevel (LALM.Base.initialStepBound h params)
        (LALM.Base.errorStepConstant h params) *
          (ε : ℝ)⁻¹ ^ 2 ≤
        (1 - confidence) * ((K : ℝ) - 1)) :
    KKT.Stochastic.IsApproximatePair
      (canonicalStoppedRestartMeasure ν K hK) f c ε
      (StoppedSafeguardedRestart.returnedPoint
        (canonicalFiniteStoppedSafeguardedRestart confidence K hK X hX initial_mem h_region))
      (StoppedSafeguardedRestart.returnedMultiplier
        (canonicalFiniteStoppedSafeguardedRestart confidence K hK X hX initial_mem h_region)) := by
  exact CertifiedStoppedSafeguardedRestart.isApproximatePair_of_iterationBound
    (canonicalFiniteStoppedSafeguardedRestart confidence K hK X hX initial_mem h_region)
    confidence_pos confidence_lt_one ε ε_pos h_iterations

/-- For confidence in `(0, 1)` and positive tolerance, the canonical finite
stopped restart at the rounded horizon returns a stochastic `ε`-KKT pair. -/
theorem epsilonRestart_isApproximatePair
    (confidence : ℝ) (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : LALM.StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (ε : ℝ≥0) (ε_pos : 0 < ε) :
    KKT.Stochastic.IsApproximatePair
      (canonicalStoppedRestartMeasure ν
        (iterationBudget h oracle params confidence ε)
        (iterationBudget_ge_two h oracle params confidence ε)) f c ε
      (StoppedSafeguardedRestart.returnedPoint
        (epsilonRestart confidence ε X hX initial_mem h_region))
      (StoppedSafeguardedRestart.returnedMultiplier
        (epsilonRestart confidence ε X hX initial_mem h_region)) := by
  simpa only [epsilonRestart] using
    isApproximatePair_of_iterationBound confidence
      (iterationBudget h oracle params confidence ε)
      (iterationBudget_ge_two h oracle params confidence ε)
      X hX initial_mem h_region confidence_pos confidence_lt_one ε ε_pos
      (iterationBudget_spec h oracle params confidence confidence_lt_one ε)

omit [IsProbabilityMeasure ν] in
/-- A nonnegative real majorant for an extended nonnegative expected cost
transfers its Big-O estimate to the real value of that cost. -/
private lemma expectedCost_isBigO_of_bound
    (cost : ℝ≥0 → CanonicalStoppedRestartSampleSpace Ξ → ℕ∞)
    (mu : ℝ≥0 → Measure (CanonicalStoppedRestartSampleSpace Ξ))
    (bound rate : ℝ≥0 → ℝ) (hboundNonneg : ∀ ε, 0 ≤ bound ε)
    (hcost : ∀ ε, ∫⁻ omega, (cost ε omega : ℝ≥0∞) ∂mu ε ≤
      ENNReal.ofReal (bound ε))
    (hboundBigO : bound =O[nhdsWithin 0 (Set.Ioi 0)] rate) :
    (fun ε ↦ ENNReal.toReal
      (∫⁻ omega, (cost ε omega : ℝ≥0∞) ∂mu ε))
      =O[nhdsWithin 0 (Set.Ioi 0)] rate := by
  have hdomination :
      (fun ε ↦ ENNReal.toReal
        (∫⁻ omega, (cost ε omega : ℝ≥0∞) ∂mu ε))
        =O[nhdsWithin 0 (Set.Ioi 0)] bound :=
    Asymptotics.isBigO_of_le _ fun ε ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
        Real.norm_eq_abs, abs_of_nonneg (hboundNonneg ε)]
      exact ENNReal.toReal_le_of_le_ofReal (hboundNonneg ε) (hcost ε)
  exact hdomination.trans hboundBigO

/-- At fixed confidence, the rounded horizon is `O(ε⁻²)` as `ε` tends to zero
from above. -/
theorem iterationBudget_isBigO
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀)
    (confidence : ℝ) :
    (fun ε : ℝ≥0 ↦
      (iterationBudget h oracle params confidence ε : ℝ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  simpa only [iterationBudget, LALM.StochasticComplexity.iterationBudget_def,
    div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    LALM.StochasticComplexity.iterationBudget_isBigO
      (LALM.StochasticComplexity.complexityConstant
         (LALM.stochasticResidualConstant h params.delta params.beta params.rho
           params.multiplierBound)
         oracle.noiseLevel (LALM.Base.initialStepBound h params)
         (LALM.Base.errorStepConstant h params) /
        (1 - confidence))

/-- At fixed confidence, the exact one-attempt SPIDER gradient budget at the
rounded horizon is `O(ε⁻³)` as `ε` tends to zero from above. -/
private lemma finiteGradientBudget_isBigO (confidence : ℝ) :
    (fun ε : ℝ≥0 ↦
      (((
        (iterationBudget h oracle params confidence ε ⌈/⌉
          (SPIDER.refreshPeriod (iterationBudget h oracle params confidence ε) : ℕ)) *
            (SPIDER.refreshBatchSize
              (iterationBudget h oracle params confidence ε) : ℕ) +
          2 * iterationBudget h oracle params confidence ε *
            (SPIDER.roundedInnerBatchSize (LALM.Base.errorStepConstant h params)
              oracle.meanSquareLipschitz
                (SPIDER.refreshPeriod (iterationBudget h oracle params confidence ε)) : ℕ) : ℕ) : ℝ)))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 3 := by
  let C : ℝ :=
    LALM.StochasticComplexity.complexityConstant
      (LALM.stochasticResidualConstant h params.delta params.beta params.rho
        params.multiplierBound)
      oracle.noiseLevel (LALM.Base.initialStepBound h params)
      (LALM.Base.errorStepConstant h params) / (1 - confidence)
  let D : ℝ := |C| + 3
  let A : ℝ :=
    2 * LALM.Base.errorStepConstant h params *
      oracle.meanSquareLipschitz ^ 2
  let M : ℝ := D * ((D + 1) + 2 * (A * (D + 1) + 1))
  refine Asymptotics.IsBigO.of_bound M ?_
  have hzeroLtOne : (0 : ℝ≥0) < 1 := by norm_num
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hzeroLtOne)] with ε hεpos hεone
  let x : ℝ := (ε : ℝ)⁻¹
  let K : ℕ := iterationBudget h oracle params confidence ε
  have hεreal : 0 < (ε : ℝ) := by
    exact_mod_cast hεpos
  have hεrealOne : (ε : ℝ) ≤ 1 := by
    exact_mod_cast hεone.le
  have hx : 1 ≤ x := by
    dsimp only [x]
    exact (one_le_inv₀ hεreal).2 hεrealOne
  have hxNonneg : 0 ≤ x := le_trans zero_le_one hx
  have hxSq : 1 ≤ x ^ 2 := by nlinarith
  have hxSqNonneg : 0 ≤ x ^ 2 := sq_nonneg x
  have hD : 1 ≤ D := by
    dsimp only [D]
    linarith [abs_nonneg C]
  have hDNonneg : 0 ≤ D := le_trans zero_le_one hD
  have hA : 0 ≤ A := by
    dsimp only [A]
    positivity [LALM.FiniteStopped.StoppedAttemptAnalysis.errorStepConstant_pos
      h params]
  have hK : 2 ≤ K := by
    dsimp only [K]
    exact iterationBudget_ge_two h oracle params confidence ε
  have hKNonneg : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
  have hKBound : (K : ℝ) ≤ D * x ^ 2 := by
    dsimp only [K]
    rw [iterationBudget]
    by_cases hC : 0 ≤ C
    · have hargument : 0 ≤ C * x ^ 2 := mul_nonneg hC hxSqNonneg
      have hceiling := Nat.ceil_lt_add_one hargument
      have hCplus : 0 ≤ C + 3 := by positivity
      have hargEq :
          LALM.StochasticComplexity.complexityConstant
            (LALM.stochasticResidualConstant h params.delta params.beta params.rho
              params.multiplierBound)
            oracle.noiseLevel (LALM.Base.initialStepBound h params)
            (LALM.Base.errorStepConstant h params) *
              (ε : ℝ)⁻¹ ^ 2 / (1 - confidence) = C * x ^ 2 := by
        dsimp only [C, x]
        ring
      have hceiling' :
          (Nat.ceil
              (LALM.StochasticComplexity.complexityConstant
                 (LALM.stochasticResidualConstant h params.delta params.beta params.rho
                   params.multiplierBound)
                 oracle.noiseLevel (LALM.Base.initialStepBound h params)
                 (LALM.Base.errorStepConstant h params) *
                (ε : ℝ)⁻¹ ^ 2 / (1 - confidence)) : ℝ) <
            C * x ^ 2 + 1 := by
        rw [hargEq]
        exact hceiling
      rw [Nat.cast_add, Nat.cast_ofNat]
      dsimp only [D]
      rw [abs_of_nonneg hC]
      nlinarith [hceiling', mul_nonneg hCplus (sub_nonneg.mpr hxSq)]
    · have hargument : C * x ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC) hxSqNonneg
      have hceiling : Nat.ceil (C * x ^ 2) = 0 :=
        Nat.ceil_eq_zero.mpr hargument
      have hargEq :
          LALM.StochasticComplexity.complexityConstant
            (LALM.stochasticResidualConstant h params.delta params.beta params.rho
              params.multiplierBound)
            oracle.noiseLevel (LALM.Base.initialStepBound h params)
            (LALM.Base.errorStepConstant h params) *
              (ε : ℝ)⁻¹ ^ 2 / (1 - confidence) = C * x ^ 2 := by
        dsimp only [C, x]
        ring
      have hceiling' :
          Nat.ceil
              (LALM.StochasticComplexity.complexityConstant
                 (LALM.stochasticResidualConstant h params.delta params.beta params.rho
                   params.multiplierBound)
                 oracle.noiseLevel (LALM.Base.initialStepBound h params)
                 (LALM.Base.errorStepConstant h params) *
                (ε : ℝ)⁻¹ ^ 2 / (1 - confidence)) = 0 := by
        rw [hargEq]
        exact hceiling
      rw [hceiling', Nat.zero_add, Nat.cast_ofNat]
      dsimp only [D]
      have hcoefficient : 0 ≤ |C| + 3 := by positivity
      have hthree : (3 : ℝ) ≤ |C| + 3 := by
        linarith [abs_nonneg C]
      have hproduct : (3 : ℝ) * 1 ≤ (|C| + 3) * x ^ 2 :=
        mul_le_mul hthree hxSq zero_le_one hcoefficient
      nlinarith
  have hrefreshRaw := SPIDER.refreshPeriod_le_sqrt_add_one K hK
  have hDsq : D ≤ D ^ 2 := by nlinarith
  have hKSquare : (K : ℝ) ≤ (D * x) ^ 2 := by
    calc
      (K : ℝ) ≤ D * x ^ 2 := hKBound
      _ ≤ D ^ 2 * x ^ 2 :=
        mul_le_mul_of_nonneg_right hDsq hxSqNonneg
      _ = (D * x) ^ 2 := by ring
  have hsqrtK : Real.sqrt K ≤ D * x := by
    have hsqrtNonneg := Real.sqrt_nonneg (K : ℝ)
    have hsqrtSquare := Real.sq_sqrt hKNonneg
    have hDxNonneg : 0 ≤ D * x := mul_nonneg hDNonneg hxNonneg
    nlinarith
  have hrefreshBound :
      ((SPIDER.refreshPeriod K : ℕ) : ℝ) ≤ (D + 1) * x := by
    calc
      ((SPIDER.refreshPeriod K : ℕ) : ℝ) ≤ Real.sqrt K + 1 := hrefreshRaw
      _ ≤ D * x + 1 := by
        simpa only [add_comm] using add_le_add_right hsqrtK 1
      _ ≤ (D + 1) * x := by nlinarith
  have hinnerRaw := SPIDER.roundedInnerBatchSize_le_linear
    (LALM.Base.errorStepConstant h params) oracle.meanSquareLipschitz
    (SPIDER.refreshPeriod K) (StoppedAttemptAnalysis.errorStepConstant_pos h params).le
  have hinnerBound :
      ((SPIDER.roundedInnerBatchSize (LALM.Base.errorStepConstant h params)
        oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℕ) : ℝ) ≤
        (A * (D + 1) + 1) * x := by
    calc
      ((SPIDER.roundedInnerBatchSize (LALM.Base.errorStepConstant h params)
        oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℕ) : ℝ) ≤
          A * (SPIDER.refreshPeriod K : ℕ) + 1 := by
        simpa only [A] using hinnerRaw
      _ ≤ A * ((D + 1) * x) + 1 := by
        gcongr
      _ ≤ (A * (D + 1) + 1) * x := by
        nlinarith [mul_nonneg hA (add_nonneg hDNonneg zero_le_one)]
  have hceilDiv := SPIDER.ceilDiv_le_refreshPeriod K hK
  have hcountNat :
      (K ⌈/⌉ (SPIDER.refreshPeriod K : ℕ)) *
          (SPIDER.refreshBatchSize K : ℕ) +
        2 * K * (SPIDER.roundedInnerBatchSize (LALM.Base.errorStepConstant h params)
          oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℕ) ≤
      (SPIDER.refreshPeriod K : ℕ) * K +
        2 * K * (SPIDER.roundedInnerBatchSize (LALM.Base.errorStepConstant h params)
          oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℕ) := by
    rw [SPIDER.refreshBatchSize_coe K hK]
    exact add_le_add (Nat.mul_le_mul_right K hceilDiv) le_rfl
  have hcountReal :
      (((
        (K ⌈/⌉ (SPIDER.refreshPeriod K : ℕ)) *
            (SPIDER.refreshBatchSize K : ℕ) +
          2 * K * (SPIDER.roundedInnerBatchSize (LALM.Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℕ) : ℕ) : ℝ)) ≤
      ((SPIDER.refreshPeriod K : ℕ) : ℝ) * K +
        2 * K * (SPIDER.roundedInnerBatchSize (LALM.Base.errorStepConstant h params)
          oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℕ) := by
    exact_mod_cast hcountNat
  have hrefreshNonneg :
      0 ≤ ((SPIDER.refreshPeriod K : ℕ) : ℝ) := Nat.cast_nonneg _
  have hinnerNonneg :
      0 ≤ ((SPIDER.roundedInnerBatchSize (LALM.Base.errorStepConstant h params)
        oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  have hrefreshWork :
      ((SPIDER.refreshPeriod K : ℕ) : ℝ) * K ≤
        ((D + 1) * x) * (D * x ^ 2) := by
    exact mul_le_mul hrefreshBound hKBound hKNonneg
      (mul_nonneg (add_nonneg hDNonneg zero_le_one) hxNonneg)
  have hinnerCoefficientNonneg : 0 ≤ A * (D + 1) + 1 := by positivity
  have hinnerWork :
      (2 : ℝ) * K * (SPIDER.roundedInnerBatchSize (LALM.Base.errorStepConstant h params)
        oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℕ) ≤
        2 * (D * x ^ 2) * ((A * (D + 1) + 1) * x) := by
    gcongr
  have hcountBound :
      (((
        (K ⌈/⌉ (SPIDER.refreshPeriod K : ℕ)) *
            (SPIDER.refreshBatchSize K : ℕ) +
          2 * K * (SPIDER.roundedInnerBatchSize (LALM.Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℕ) : ℕ) : ℝ)) ≤
      M * x ^ 3 := by
    calc
      (((
        (K ⌈/⌉ (SPIDER.refreshPeriod K : ℕ)) *
            (SPIDER.refreshBatchSize K : ℕ) +
          2 * K * (SPIDER.roundedInnerBatchSize (LALM.Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℕ) : ℕ) : ℝ)) ≤
          ((SPIDER.refreshPeriod K : ℕ) : ℝ) * K +
            2 * K * (SPIDER.roundedInnerBatchSize (LALM.Base.errorStepConstant h params)
              oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℕ) := hcountReal
      _ ≤ ((D + 1) * x) * (D * x ^ 2) +
          2 * (D * x ^ 2) * ((A * (D + 1) + 1) * x) :=
        add_le_add hrefreshWork hinnerWork
      _ = M * x ^ 3 := by
        dsimp only [M]
        ring
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hxNonneg 3)]
  simpa only [K, x] using hcountBound

/-- At fixed confidence in `(0, 1)`, the expected active transitions of the
rounded canonical restart are `O(ε⁻²)` as `ε` tends to zero from above. -/
theorem expectedTotalIterations_isBigO
    (confidence : ℝ) (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : LALM.StochasticRun.Localization.RegionCondition
      h oracle params confidence X) :
    (fun ε : ℝ≥0 ↦ ENNReal.toReal
      (∫⁻ omega,
        (StoppedSafeguardedRestart.totalIterations
          (epsilonRestart confidence ε X hX initial_mem h_region) omega : ℝ≥0∞)
        ∂canonicalStoppedRestartMeasure ν
          (iterationBudget h oracle params confidence ε)
          (iterationBudget_ge_two h oracle params confidence ε)))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  let bound : ℝ≥0 → ℝ := fun ε ↦
    (iterationBudget h oracle params confidence ε : ℝ) / (1 - confidence)
  have hboundNonneg (ε : ℝ≥0) : 0 ≤ bound ε := by
    dsimp only [bound]
    exact div_nonneg (Nat.cast_nonneg _) (sub_pos.mpr confidence_lt_one).le
  have hboundBigO :
      bound =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2) := by
    have hscaled := (iterationBudget_isBigO h oracle params confidence).const_mul_left
      ((1 - confidence)⁻¹)
    simpa only [bound, div_eq_mul_inv, mul_comm] using hscaled
  let cost : ℝ≥0 → CanonicalStoppedRestartSampleSpace Ξ → ℕ∞ := fun ε omega ↦
    StoppedSafeguardedRestart.totalIterations
      (epsilonRestart confidence ε X hX initial_mem h_region) omega
  let mu : ℝ≥0 → Measure (CanonicalStoppedRestartSampleSpace Ξ) := fun ε ↦
    canonicalStoppedRestartMeasure ν
      (iterationBudget h oracle params confidence ε)
      (iterationBudget_ge_two h oracle params confidence ε)
  have hcost : ∀ ε, ∫⁻ omega, (cost ε omega : ℝ≥0∞) ∂mu ε ≤
      ENNReal.ofReal (bound ε) := by
    intro ε
    simpa only [cost, mu, bound, epsilonRestart, certifiedRestart,
      CertifiedStoppedSafeguardedRestart.canonical] using
      (certifiedRestart confidence (iterationBudget h oracle params confidence ε)
        (iterationBudget_ge_two h oracle params confidence ε)
        X hX initial_mem h_region confidence_pos confidence_lt_one).expectedTotalIterations_le
        confidence_pos confidence_lt_one
  have hresult := expectedCost_isBigO_of_bound cost mu bound
    (fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2) hboundNonneg hcost hboundBigO
  simpa only [cost, mu] using hresult

/-- At fixed confidence in `(0, 1)`, the expected stochastic-gradient count of
the rounded canonical restart is `O(ε⁻³)` as `ε` tends to zero from above. -/
theorem expectedGradientEvaluationCount_isBigO
    (confidence : ℝ) (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : LALM.StochasticRun.Localization.RegionCondition
      h oracle params confidence X) :
    (fun ε : ℝ≥0 ↦ ENNReal.toReal
      (∫⁻ omega,
        (StoppedSafeguardedRestart.gradientEvaluationCount
          (epsilonRestart confidence ε X hX initial_mem h_region) omega : ℝ≥0∞)
        ∂canonicalStoppedRestartMeasure ν
          (iterationBudget h oracle params confidence ε)
          (iterationBudget_ge_two h oracle params confidence ε)))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 3 := by
  let bound : ℝ≥0 → ℝ := fun ε ↦
    (((
      (iterationBudget h oracle params confidence ε ⌈/⌉
        (SPIDER.refreshPeriod (iterationBudget h oracle params confidence ε) : ℕ)) *
          (SPIDER.refreshBatchSize
            (iterationBudget h oracle params confidence ε) : ℕ) +
        2 * iterationBudget h oracle params confidence ε *
          (SPIDER.roundedInnerBatchSize (LALM.Base.errorStepConstant h params)
            oracle.meanSquareLipschitz
                (SPIDER.refreshPeriod (iterationBudget h oracle params confidence ε)) : ℕ) : ℕ) : ℝ) / (1 - confidence))
  have hboundNonneg (ε : ℝ≥0) : 0 ≤ bound ε := by
    dsimp only [bound]
    exact div_nonneg (Nat.cast_nonneg _) (sub_pos.mpr confidence_lt_one).le
  have hboundBigO :
      bound =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 3) := by
    have hscaled := (finiteGradientBudget_isBigO
      (h := h) (oracle := oracle) (params := params) confidence).const_mul_left
      ((1 - confidence)⁻¹)
    simpa only [bound, div_eq_mul_inv, mul_comm] using hscaled
  let cost : ℝ≥0 → CanonicalStoppedRestartSampleSpace Ξ → ℕ∞ := fun ε omega ↦
    StoppedSafeguardedRestart.gradientEvaluationCount
      (epsilonRestart confidence ε X hX initial_mem h_region) omega
  let mu : ℝ≥0 → Measure (CanonicalStoppedRestartSampleSpace Ξ) := fun ε ↦
    canonicalStoppedRestartMeasure ν
      (iterationBudget h oracle params confidence ε)
      (iterationBudget_ge_two h oracle params confidence ε)
  have hcost : ∀ ε, ∫⁻ omega, (cost ε omega : ℝ≥0∞) ∂mu ε ≤
      ENNReal.ofReal (bound ε) := by
    intro ε
    simpa only [cost, mu, bound, epsilonRestart] using
      expectedGradientEvaluationCount_le confidence
        (iterationBudget h oracle params confidence ε)
        (iterationBudget_ge_two h oracle params confidence ε)
        X hX initial_mem h_region confidence_pos confidence_lt_one
  have hresult := expectedCost_isBigO_of_bound cost mu bound
    (fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 3) hboundNonneg hcost hboundBigO
  simpa only [cost, mu] using hresult

/-- At fixed confidence in `(0, 1)`, the expected constraint evaluation count of
the rounded canonical restart is `O(ε⁻²)` as `ε` tends to zero from above. -/
theorem expectedConstraintEvaluationCount_isBigO
    (confidence : ℝ) (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : LALM.StochasticRun.Localization.RegionCondition
      h oracle params confidence X) :
    (fun ε : ℝ≥0 ↦ ENNReal.toReal
      (∫⁻ omega,
        (StoppedSafeguardedRestart.constraintEvaluationCount
          (epsilonRestart confidence ε X hX initial_mem h_region) omega : ℝ≥0∞)
        ∂canonicalStoppedRestartMeasure ν
          (iterationBudget h oracle params confidence ε)
          (iterationBudget_ge_two h oracle params confidence ε)))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  simpa only [StoppedSafeguardedRestart.constraintEvaluationCount,
    StoppedSafeguardedRestart.totalIterations] using
    expectedTotalIterations_isBigO confidence confidence_pos confidence_lt_one
      X hX initial_mem h_region

/-- At fixed confidence in `(0, 1)`, the expected Jacobian evaluation count of
the rounded canonical restart is `O(ε⁻²)` as `ε` tends to zero from above. -/
theorem expectedJacobianEvaluationCount_isBigO
    (confidence : ℝ) (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : LALM.StochasticRun.Localization.RegionCondition
      h oracle params confidence X) :
    (fun ε : ℝ≥0 ↦ ENNReal.toReal
      (∫⁻ omega,
        (StoppedSafeguardedRestart.jacobianEvaluationCount
          (epsilonRestart confidence ε X hX initial_mem h_region) omega : ℝ≥0∞)
        ∂canonicalStoppedRestartMeasure ν
          (iterationBudget h oracle params confidence ε)
          (iterationBudget_ge_two h oracle params confidence ε)))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  simpa only [StoppedSafeguardedRestart.jacobianEvaluationCount,
    StoppedSafeguardedRestart.totalIterations] using
    expectedTotalIterations_isBigO confidence confidence_pos confidence_lt_one
      X hX initial_mem h_region

/-- At fixed confidence in `(0, 1)`, the expected exact linear-system solve count
of the rounded canonical restart is `O(ε⁻²)` as `ε` tends to zero from above. -/
theorem expectedLinearSystemSolveCount_isBigO
    (confidence : ℝ) (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : LALM.StochasticRun.Localization.RegionCondition
      h oracle params confidence X) :
    (fun ε : ℝ≥0 ↦ ENNReal.toReal
      (∫⁻ omega,
        (StoppedSafeguardedRestart.linearSystemSolveCount
          (epsilonRestart confidence ε X hX initial_mem h_region) omega : ℝ≥0∞)
        ∂canonicalStoppedRestartMeasure ν
          (iterationBudget h oracle params confidence ε)
          (iterationBudget_ge_two h oracle params confidence ε)))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  simpa only [StoppedSafeguardedRestart.linearSystemSolveCount,
    StoppedSafeguardedRestart.totalIterations] using
    expectedTotalIterations_isBigO confidence confidence_pos confidence_lt_one
      X hX initial_mem h_region

/-- At fixed confidence in `(0, 1)`, the expected localization membership test
count of the rounded canonical restart is `O(ε⁻²)` as `ε` tends to zero from above. -/
theorem expectedMembershipTestCount_isBigO
    (confidence : ℝ) (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : LALM.StochasticRun.Localization.RegionCondition
      h oracle params confidence X) :
    (fun ε : ℝ≥0 ↦ ENNReal.toReal
      (∫⁻ omega,
        (StoppedSafeguardedRestart.membershipTestCount
          (epsilonRestart confidence ε X hX initial_mem h_region) omega : ℝ≥0∞)
        ∂canonicalStoppedRestartMeasure ν
          (iterationBudget h oracle params confidence ε)
          (iterationBudget_ge_two h oracle params confidence ε)))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  simpa only [StoppedSafeguardedRestart.membershipTestCount,
    StoppedSafeguardedRestart.totalIterations] using
    expectedTotalIterations_isBigO confidence confidence_pos confidence_lt_one
      X hX initial_mem h_region

end LALM.FiniteStopped.CanonicalStoppedRestart

end

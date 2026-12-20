/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Restart
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticTrace
public import Mathlib.Algebra.Order.Floor.Div
import ReasLib.Data.ENat.PrefixSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Work bounds for safeguarded LALM restarts

Each attempt is charged for the prefix through the earlier of the first localization
exit and the horizon. The total iteration and SPIDER gradient counts are bounded by
their full-horizon budgets times the number of attempts. One logical constraint
evaluation, Jacobian evaluation, linear solve, and membership test is charged per
transition. A uniform success probability of at least one minus confidence yields
expected costs bounded by the per-attempt budgets divided by one minus confidence.
-/

public section

open MeasureTheory
open LALM.StochasticRun.UniformOutput
open scoped BigOperators ENNReal NNReal

namespace LALM

open StochasticRun.Localization

universe u v

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : LALM.Parameters h x₀ multiplier₀}

namespace RestartAccounting

/-- The charged number of prefix iterations before a
horizon, truncated at the first localization exit. -/
noncomputable def truncatedIterations (K : ℕ) (exitTime : ℕ∞) : ℕ :=
  min K (exitTime.untopD K)

/-- A horizon-truncated iteration count never exceeds the horizon. -/
theorem truncatedIterations_le (K : ℕ) (exitTime : ℕ∞) :
    truncatedIterations K exitTime ≤ K := by
  exact min_le_left K (exitTime.untopD K)

end RestartAccounting

namespace SafeguardedRestart

variable {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}

/-- The charged prefix length of attempt `i`, truncated at localization exit.
The underlying `attempt` is still a full-tail witness; only this prefix is
interpreted as executed work. -/
noncomputable def attemptIterations
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (ω : Ω) : ℕ :=
  RestartAccounting.truncatedIterations K
    (StochasticRun.Localization.exitTime (restart.attempt i) X ω)

/-- No restart attempt is charged more than `K` prefix iterations. -/
theorem attemptIterations_le
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (ω : Ω) : restart.attemptIterations i ω ≤ K := by
  exact RestartAccounting.truncatedIterations_le K _

/-- The charged iterations are the first-exit-
truncated prefix length. -/
theorem attemptIterations_eq_firstExitCharge
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (ω : Ω) :
    restart.attemptIterations i ω =
      RestartAccounting.truncatedIterations K
        (StochasticRun.Localization.exitTime (restart.attempt i) X ω) := by
  rfl

/-- The accumulated cost of all attempted runs. -/
noncomputable def accumulatedCost
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (cost : ℕ → Ω → ℕ) (ω : Ω) : ℕ∞ :=
  ENat.prefixSum (restart.attemptCount ω) (fun i ↦ cost i ω)

/-- The total number of transitions charged through the accepted prefix.  The
latent full-tail witness is not an execution trace after its first exit. -/
noncomputable def totalIterations
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) : ℕ∞ :=
  restart.accumulatedCost restart.attemptIterations ω

/-- Total work is at most `K` times the number of attempted runs. -/
theorem totalIterations_le_attemptCount_mul
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) :
    restart.totalIterations ω ≤ restart.attemptCount ω * K := by
  -- Transfer the pointwise horizon bound through accumulated cost.
  exact ENat.prefixSum_le_mul _ _ K (by omega)
    (fun i ↦ restart.attemptIterations_le i ω)

/-- At most `K ⌈/⌉ q` indices below a prefix of
length at most `K` are divisible by positive `q`. -/
private lemma refreshIndexCard_le_ceilDiv
    (L K q : ℕ) (hq : 0 < q) (hLK : L ≤ K) :
    ((Finset.range L).filter (fun k ↦ k % q = 0)).card ≤ K ⌈/⌉ q := by
  have hKq : K ≤ (K ⌈/⌉ q) * q := by
    simpa only [mul_comm] using (ceilDiv_le_iff_le_mul hq).mp (le_refl (K ⌈/⌉ q))
  have hcard : ((Finset.range L).filter (fun k ↦ k % q = 0)).card ≤
      (Finset.range (K ⌈/⌉ q)).card := by
    apply Finset.card_le_card_of_injOn (fun k ↦ k / q)
    · intro k hk
      have hk' := Finset.mem_filter.mp hk
      apply Finset.mem_range.mpr
      rw [Nat.div_lt_iff_lt_mul hq]
      exact lt_of_lt_of_le (lt_of_lt_of_le (Finset.mem_range.mp hk'.1) hLK) hKq
    · intro a ha b hb hab
      change a / q = b / q at hab
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      have harepr := Nat.div_add_mod a q
      have hbrepr := Nat.div_add_mod b q
      calc
        a = q * (a / q) + a % q := harepr.symm
        _ = q * (a / q) := by rw [ha'.2, Nat.add_zero]
        _ = q * (b / q) := by rw [hab]
        _ = q * (b / q) + b % q := by rw [hb'.2, Nat.add_zero]
        _ = b := hbrepr
  simpa only [Finset.card_range] using hcard

/-- The stochastic-gradient evaluations charged to one truncated SPIDER
prefix. -/
noncomputable def attemptGradientEvaluationCount
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (ω : Ω) : ℕ :=
  LALM.StochasticRun.Trajectory.gradientEvaluationCount (restart.attempt i)
    (restart.attemptIterations i ω)

/-- One attempt uses at most the prescribed full-run SPIDER gradient budget. -/
theorem attemptGradientEvaluationCount_le
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (ω : Ω) :
    restart.attemptGradientEvaluationCount i ω ≤
      (K ⌈/⌉ (SPIDER.refreshPeriod K : ℕ)) * (SPIDER.refreshBatchSize K : ℕ) +
        2 * K * (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℕ) := by
  -- Count refresh indices and bound all recursive updates by the prefix length.
  let L := restart.attemptIterations i ω
  have hL : L ≤ K := restart.attemptIterations_le i ω
  have hq : 0 < (SPIDER.refreshPeriod K : ℕ) := (SPIDER.refreshPeriod K).pos
  have hrefresh := refreshIndexCard_le_ceilDiv L K
    (SPIDER.refreshPeriod K : ℕ) hq hL
  unfold attemptGradientEvaluationCount
  rw [LALM.StochasticRun.Trajectory.gradientEvaluationCount_spec (restart.attempt i)]
  calc
    (∑ k ∈ Finset.range L,
        if k % (SPIDER.refreshPeriod K : ℕ) = 0 then
          (SPIDER.refreshBatchSize K : ℕ)
        else 2 * (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℕ)) ≤
        ∑ k ∈ Finset.range L,
          ((if k % (SPIDER.refreshPeriod K : ℕ) = 0 then
              (SPIDER.refreshBatchSize K : ℕ) else 0) +
            2 * (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
                oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℕ)) := by
      apply Finset.sum_le_sum
      intro k hk
      split <;> omega
    _ = ((Finset.range L).filter
          (fun k ↦ k % (SPIDER.refreshPeriod K : ℕ) = 0)).card *
          (SPIDER.refreshBatchSize K : ℕ) +
        L * (2 * (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℕ)) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_id]
    _ ≤ (K ⌈/⌉ (SPIDER.refreshPeriod K : ℕ)) *
          (SPIDER.refreshBatchSize K : ℕ) +
        K * (2 * (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℕ)) :=
      add_le_add (Nat.mul_le_mul_right _ hrefresh) (Nat.mul_le_mul_right _ hL)
    _ = (K ⌈/⌉ (SPIDER.refreshPeriod K : ℕ)) *
          (SPIDER.refreshBatchSize K : ℕ) +
        2 * K * (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℕ) := by ring

/-- The total stochastic-gradient evaluation count across all attempts. -/
noncomputable def gradientEvaluationCount
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) : ℕ∞ :=
  restart.accumulatedCost restart.attemptGradientEvaluationCount ω

/-- The total gradient count is bounded by the per-attempt budget times attempts. -/
theorem gradientEvaluationCount_le
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) :
    restart.gradientEvaluationCount ω ≤ restart.attemptCount ω *
      ((K ⌈/⌉ (SPIDER.refreshPeriod K : ℕ)) * (SPIDER.refreshBatchSize K : ℕ) +
        2 * K * (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℕ)) := by
  -- Transfer the fixed SPIDER budget through accumulated cost.
  have hbudget : 0 <
      (K ⌈/⌉ (SPIDER.refreshPeriod K : ℕ)) * (SPIDER.refreshBatchSize K : ℕ) +
        2 * K * (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℕ) := by
    have hinner := (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
        oracle.meanSquareLipschitz (SPIDER.refreshPeriod K)).pos
    have hsecond : 0 < 2 * K * (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
        oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℕ) := by
      positivity
    exact lt_of_lt_of_le hsecond (Nat.le_add_left _ _)
  exact ENat.prefixSum_le_mul _ _ _ hbudget
    (fun i ↦ restart.attemptGradientEvaluationCount_le i ω)

/-- The logical constraint-evaluation count, one per transition. -/
noncomputable def constraintEvaluationCount
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) : ℕ∞ :=
  restart.totalIterations ω

/-- The constraint counter equals the executed-transition count. -/
theorem constraintEvaluationCount_eq_totalIterations
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) : restart.constraintEvaluationCount ω = restart.totalIterations ω := by
  rfl

/-- The logical Jacobian-evaluation count, one per transition. -/
noncomputable def jacobianEvaluationCount
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) : ℕ∞ :=
  restart.totalIterations ω

/-- The Jacobian counter equals the executed-transition count. -/
theorem jacobianEvaluationCount_eq_totalIterations
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) : restart.jacobianEvaluationCount ω = restart.totalIterations ω := by
  rfl

/-- The logical linear-system solve count, one per transition. -/
noncomputable def linearSystemSolveCount
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) : ℕ∞ :=
  restart.totalIterations ω

/-- The linear-system solve counter equals the transition count. -/
theorem linearSystemSolveCount_eq_totalIterations
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) : restart.linearSystemSolveCount ω = restart.totalIterations ω := by
  rfl

/-- The abstract localization-membership cost model, charging one logical test per
transition. It is an accounting specification, not an executable membership oracle. -/
noncomputable def membershipTestCount
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) : ℕ∞ :=
  restart.totalIterations ω

/-- The membership-test counter equals the transition count. -/
theorem membershipTestCount_eq_totalIterations
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) : restart.membershipTestCount ω = restart.totalIterations ω := by
  rfl

/-- A pointwise per-attempt budget bounds the
expected accumulated extended-natural cost. -/
private lemma lintegralCost_le_attemptCount_mul
    (K : ℕ) (hK : 2 ≤ K) (X : Set (EuclideanSpace ℝ (Fin n)))
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (cost : Ω → ℕ∞) (budget : ℕ)
    (hcost : ∀ ω, cost ω ≤ restart.attemptCount ω * budget) :
    ∫⁻ ω, (cost ω : ℝ≥0∞) ∂ℙ ≤
      (∫⁻ ω, (restart.attemptCount ω : ℝ≥0∞) ∂ℙ) * budget := by
  -- Coerce the pointwise accounting inequality and pull out the finite budget.
  have hcoerced (ω : Ω) :
      (cost ω : ℝ≥0∞) ≤ (restart.attemptCount ω : ℝ≥0∞) * budget := by
    simpa only [ENat.toENNReal_mul, ENat.toENNReal_coe] using
      ENat.toENNReal_mono (hcost ω)
  calc
    (∫⁻ ω, (cost ω : ℝ≥0∞) ∂ℙ) ≤
        ∫⁻ ω, (restart.attemptCount ω : ℝ≥0∞) * budget ∂ℙ :=
      lintegral_mono hcoerced
    _ = (∫⁻ ω, (restart.attemptCount ω : ℝ≥0∞) ∂ℙ) * budget := by
      rw [lintegral_mul_const']
      exact ENNReal.natCast_ne_top budget

/-- Coercing a positive-denominator geometric budget
commutes with multiplication by its finite natural cost. -/
private lemma geometricBudget_ofReal
    (confidence : ℝ) (confidence_lt_one : confidence < 1) (budget : ℕ) :
    ENNReal.ofReal (1 / (1 - confidence)) * budget =
      ENNReal.ofReal ((budget : ℝ) / (1 - confidence)) := by
  -- Move the finite budget into `ofReal`, then commute the real factors.
  have honeMinusConfidence : 0 < 1 - confidence := sub_pos.mpr confidence_lt_one
  calc
    ENNReal.ofReal (1 / (1 - confidence)) * budget =
        ENNReal.ofReal (1 / (1 - confidence)) *
          ENNReal.ofReal (budget : ℝ) := by
      rw [ENNReal.ofReal_natCast]
    _ = ENNReal.ofReal ((1 / (1 - confidence)) * (budget : ℝ)) :=
      (ENNReal.ofReal_mul (one_div_nonneg.mpr honeMinusConfidence.le)).symm
    _ = ENNReal.ofReal ((budget : ℝ) / (1 - confidence)) := by
      rw [one_div, div_eq_mul_inv, mul_comm]

/-- A deterministic per-attempt budget inherits the
geometric expected-attempt factor. -/
private lemma expectedCost_le
    (K : ℕ) (hK : 2 ≤ K) (confidence : ℝ)
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (h_region : RegionCondition h oracle params confidence X)
    (cost : Ω → ℕ∞) (budget : ℕ)
    (hcost : ∀ ω, cost ω ≤ restart.attemptCount ω * budget) :
    ∫⁻ ω, (cost ω : ℝ≥0∞) ∂ℙ ≤
      ENNReal.ofReal ((budget : ℝ) / (1 - confidence)) := by
  -- First transfer the pointwise budget, then insert the geometric attempt bound.
  calc
    (∫⁻ ω, (cost ω : ℝ≥0∞) ∂ℙ) ≤
        (∫⁻ ω, (restart.attemptCount ω : ℝ≥0∞) ∂ℙ) * budget :=
      lintegralCost_le_attemptCount_mul K hK X restart cost budget hcost
    _ ≤ ENNReal.ofReal (1 / (1 - confidence)) * budget :=
      mul_le_mul_left (expectedAttemptCount_le K hK confidence confidence_pos
        confidence_lt_one X hX initial_mem restart h_region) budget
    _ = ENNReal.ofReal ((budget : ℝ) / (1 - confidence)) :=
      geometricBudget_ofReal confidence confidence_lt_one budget

/-- Expected executed iterations are at most the
horizon times the geometric expected-attempt factor. -/
private lemma expectedTotalIterations_le
    (K : ℕ) (hK : 2 ≤ K) (confidence : ℝ)
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (h_region : RegionCondition h oracle params confidence X) :
    ∫⁻ ω, (restart.totalIterations ω : ℝ≥0∞) ∂ℙ ≤
      ENNReal.ofReal ((K : ℝ) / (1 - confidence)) := by
  -- Apply the generic transfer to the public per-attempt iteration bound.
  exact expectedCost_le K hK confidence confidence_pos confidence_lt_one X hX
    initial_mem restart h_region restart.totalIterations K
      restart.totalIterations_le_attemptCount_mul

/-- The expected stochastic-gradient count is at most the full-run
SPIDER budget multiplied by `1 / (1 - confidence)`. -/
theorem expectedGradientEvaluationCount_le
    (K : ℕ) (hK : 2 ≤ K) (confidence : ℝ)
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (h_region : RegionCondition h oracle params confidence X) :
    ∫⁻ ω, (restart.gradientEvaluationCount ω : ℝ≥0∞) ∂ℙ ≤
      ENNReal.ofReal
        (((((K ⌈/⌉ (SPIDER.refreshPeriod K : ℕ)) *
          (SPIDER.refreshBatchSize K : ℕ) +
          2 * K * (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
              oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℕ) : ℕ) : ℝ)) /
            (1 - confidence)) := by
  -- Transfer the full-run SPIDER budget through the expected attempt count.
  simpa only using expectedCost_le K hK confidence confidence_pos
    confidence_lt_one X hX initial_mem restart h_region
      restart.gradientEvaluationCount
      ((K ⌈/⌉ (SPIDER.refreshPeriod K : ℕ)) *
        (SPIDER.refreshBatchSize K : ℕ) +
        2 * K * (SPIDER.roundedInnerBatchSize (Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℕ))
      restart.gradientEvaluationCount_le

/-- The expected logical constraint-evaluation count is at
most `K / (1 - confidence)`. -/
theorem expectedConstraintEvaluationCount_le
    (K : ℕ) (hK : 2 ≤ K) (confidence : ℝ)
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (h_region : RegionCondition h oracle params confidence X) :
    ∫⁻ ω, (restart.constraintEvaluationCount ω : ℝ≥0∞) ∂ℙ ≤
      ENNReal.ofReal ((K : ℝ) / (1 - confidence)) := by
  -- Replace the logical counter by the shared executed-iteration counter.
  simpa only [constraintEvaluationCount_eq_totalIterations] using
    expectedTotalIterations_le K hK confidence confidence_pos confidence_lt_one
      X hX initial_mem restart h_region

/-- The expected logical Jacobian-evaluation count is at
most `K / (1 - confidence)`. -/
theorem expectedJacobianEvaluationCount_le
    (K : ℕ) (hK : 2 ≤ K) (confidence : ℝ)
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (h_region : RegionCondition h oracle params confidence X) :
    ∫⁻ ω, (restart.jacobianEvaluationCount ω : ℝ≥0∞) ∂ℙ ≤
      ENNReal.ofReal ((K : ℝ) / (1 - confidence)) := by
  -- Replace the logical counter by the shared executed-iteration counter.
  simpa only [jacobianEvaluationCount_eq_totalIterations] using
    expectedTotalIterations_le K hK confidence confidence_pos confidence_lt_one
      X hX initial_mem restart h_region

/-- The expected logical linear-system solve count is at
most `K / (1 - confidence)`. -/
theorem expectedLinearSystemSolveCount_le
    (K : ℕ) (hK : 2 ≤ K) (confidence : ℝ)
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (h_region : RegionCondition h oracle params confidence X) :
    ∫⁻ ω, (restart.linearSystemSolveCount ω : ℝ≥0∞) ∂ℙ ≤
      ENNReal.ofReal ((K : ℝ) / (1 - confidence)) := by
  -- Replace the logical counter by the shared executed-iteration counter.
  simpa only [linearSystemSolveCount_eq_totalIterations] using
    expectedTotalIterations_le K hK confidence confidence_pos confidence_lt_one
      X hX initial_mem restart h_region

/-- The expected localization-membership test count is at
most `K / (1 - confidence)`. -/
theorem expectedMembershipTestCount_le
    (K : ℕ) (hK : 2 ≤ K) (confidence : ℝ)
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (h_region : RegionCondition h oracle params confidence X) :
    ∫⁻ ω, (restart.membershipTestCount ω : ℝ≥0∞) ∂ℙ ≤
      ENNReal.ofReal ((K : ℝ) / (1 - confidence)) := by
  -- Replace the membership-test counter by the executed-iteration counter.
  simpa only [membershipTestCount_eq_totalIterations] using
    expectedTotalIterations_le K hK confidence confidence_pos confidence_lt_one
      X hX initial_mem restart h_region

end SafeguardedRestart

end LALM

end

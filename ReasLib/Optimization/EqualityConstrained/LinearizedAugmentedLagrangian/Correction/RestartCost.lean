/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionRestart
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.IterationBudget
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.Trace
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.RestartCost
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Basic.Real.ENatENNReal
public import ReasLib.Data.ENat.PrefixSum
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.RestartBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Work accounting for corrected safeguarded restarts

Each attempt is charged for the transitions it executes up to its first
localization exit or the horizon. The counters accumulate work through the
first accepted attempt and take the value infinity on nontermination.
Gradient work follows the SPIDER batch schedule. Each corrected transition
charges two constraint evaluations, two Jacobian evaluations, one primal
solve, one correction solve, and one membership test.

A uniform per-attempt budget gives an expected cost bound by multiplying
that budget by the geometric expected-attempt bound.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace LALM.Correction

universe u v

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}

namespace SafeguardedRestart


variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : Parameters h x₀ multiplier₀}
variable {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}

/-- The iterations executed by corrected attempt `i`, truncated at its first
localization exit. -/
@[expose] noncomputable def attemptIterations
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (ω : Ω) : ℕ :=
  RestartAccounting.truncatedIterations K
    (StochasticRun.Localization.exitTime (restart.attempt i) X ω)

/-- No corrected restart attempt executes more than `K` iterations. -/
theorem attemptIterations_le
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (ω : Ω) :
    restart.attemptIterations i ω ≤ K := by
  -- Apply the canonical truncation bound at this attempt's exit time.
  exact RestartAccounting.truncatedIterations_le K _

/-- The accumulated corrected-attempt cost, using the canonical extended
restart accounting and hence equal to `⊤` on nontermination. -/
@[expose] noncomputable def accumulatedCost
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (cost : ℕ → Ω → ℕ) (ω : Ω) : ℕ∞ :=
  ENat.prefixSum (restart.attemptCount ω) (fun i ↦ cost i ω)

/-- At a finite corrected attempt count, accumulated cost is the finite sum of
the per-attempt costs. -/
theorem accumulatedCost_eq_sum
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (cost : ℕ → Ω → ℕ) (ω : Ω) (h_count : restart.attemptCount ω ≠ ⊤) :
    restart.accumulatedCost cost ω =
      ∑ i ∈ Finset.range ((restart.attemptCount ω).untop h_count), cost i ω := by
  exact ENat.prefixSum_eq_sum (restart.attemptCount ω) (fun i ↦ cost i ω) h_count

/-- A nonterminating corrected restart has infinite accumulated cost. -/
theorem accumulatedCost_eq_top
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (cost : ℕ → Ω → ℕ) (ω : Ω) (h_count : restart.attemptCount ω = ⊤) :
    restart.accumulatedCost cost ω = ⊤ := by
  exact ENat.prefixSum_eq_top (restart.attemptCount ω) (fun i ↦ cost i ω) h_count

/-- A positive uniform per-attempt budget bounds
the corrected accumulated cost by attempt count times that budget. -/
theorem accumulatedCost_le_attemptCount_mul
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (cost : ℕ → Ω → ℕ) (ω : Ω) (budget : ℕ)
    (hbudget : 0 < budget) (hcost : ∀ i, cost i ω ≤ budget) :
    restart.accumulatedCost cost ω ≤ restart.attemptCount ω * budget := by
  exact ENat.prefixSum_le_mul (restart.attemptCount ω) (fun i ↦ cost i ω)
    budget hbudget hcost

/-- The total number of corrected stochastic transitions actually executed
through the first accepted attempt. -/
@[expose] noncomputable def totalIterations
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) : ℕ∞ :=
  restart.accumulatedCost restart.attemptIterations ω

/-- Corrected total work is at most `K` times the number of attempted runs. -/
theorem totalIterations_le_attemptCount_mul
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) :
    restart.totalIterations ω ≤ restart.attemptCount ω * K := by
  -- Transfer the per-attempt horizon bound through accumulated cost.
  have hKPos : 0 < K := by
    omega
  exact restart.accumulatedCost_le_attemptCount_mul restart.attemptIterations ω K
    hKPos
    (fun i ↦ restart.attemptIterations_le i ω)

/-- A nonterminating corrected restart has infinite total iteration count. -/
theorem totalIterations_eq_top
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) (h_count : restart.attemptCount ω = ⊤) :
    restart.totalIterations ω = ⊤ := by
  -- Total iterations are the accumulated truncated-attempt costs.
  exact restart.accumulatedCost_eq_top restart.attemptIterations ω h_count

/-- The stochastic-gradient evaluations made by one truncated corrected attempt. -/
@[expose] noncomputable def attemptGradientEvaluationCount
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (ω : Ω) : ℕ :=
  (restart.attempt i).gradientEvaluationCount (restart.attemptIterations i ω)

/-- The corrected per-attempt gradient counter is evaluated at the number of
iterations actually executed. -/
theorem attemptGradientEvaluationCount_def
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (ω : Ω) :
    restart.attemptGradientEvaluationCount i ω =
      (restart.attempt i).gradientEvaluationCount
        (restart.attemptIterations i ω) := by
  rfl

/-- One corrected attempt uses at most its prescribed full-run gradient budget. -/
theorem attemptGradientEvaluationCount_le
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) (ω : Ω) :
    restart.attemptGradientEvaluationCount i ω ≤
      (restart.attempt i).gradientEvaluationCount K := by
  -- Enlarge the nonnegative batch-cost sum from the executed prefix to the horizon.
  rw [attemptGradientEvaluationCount_def,
    (restart.attempt i).gradientEvaluationCount_spec,
    (restart.attempt i).gradientEvaluationCount_spec]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (restart.attemptIterations_le i ω))
    (fun _ _ _ ↦ Nat.zero_le _)

/-- The total corrected SPIDER gradient-evaluation count across all attempts. -/
@[expose] noncomputable def gradientEvaluationCount
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) : ℕ∞ :=
  restart.accumulatedCost restart.attemptGradientEvaluationCount ω

/-- The total deterministic constraint-evaluation count across corrected attempts,
with one base and one SOC evaluation per executed transition. -/
@[expose] noncomputable def constraintEvaluationCount
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) : ℕ∞ :=
  2 * restart.totalIterations ω

/-- The total deterministic Jacobian-evaluation count across corrected attempts,
with one base and one SOC evaluation per executed transition. -/
@[expose] noncomputable def jacobianEvaluationCount
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) : ℕ∞ :=
  2 * restart.totalIterations ω

/-- The total primal model solve count across corrected attempts. -/
@[expose] noncomputable def primalSolveCount
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) : ℕ∞ :=
  restart.totalIterations ω

/-- The total correction solve count across corrected attempts. -/
@[expose] noncomputable def correctionSolveCount
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) : ℕ∞ :=
  restart.totalIterations ω

/-- The prescribed localization-membership cost model assigns one membership
test to each executed corrected transition. -/
@[expose] noncomputable def membershipTestCount
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) : ℕ∞ :=
  restart.totalIterations ω

/-- The corrected total gradient count is bounded by the full-attempt budget
times the number of attempted runs. -/
theorem gradientEvaluationCount_le
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) :
    restart.gradientEvaluationCount ω ≤
      restart.attemptCount ω * (restart.attempt 0).gradientEvaluationCount K := by
  -- The full-attempt gradient budget is positive because the horizon is nonempty.
  have hbudget : 0 < (restart.attempt 0).gradientEvaluationCount K := by
    rw [(restart.attempt 0).gradientEvaluationCount_spec]
    refine Finset.sum_pos ?_ ?_
    · intro k hk
      split
      · exact (SPIDER.refreshBatchSize K).pos
      · positivity
    · have hKPos : 0 < K := by
        omega
      exact ⟨0, Finset.mem_range.mpr hKPos⟩
  -- All attempts have the same schedule, so their full-prefix counts agree.
  have hfull (i : ℕ) :
      (restart.attempt i).gradientEvaluationCount K =
        (restart.attempt 0).gradientEvaluationCount K := by
    rw [(restart.attempt i).gradientEvaluationCount_spec,
      (restart.attempt 0).gradientEvaluationCount_spec]
  exact restart.accumulatedCost_le_attemptCount_mul
    restart.attemptGradientEvaluationCount ω _ hbudget
    (fun i ↦ (restart.attemptGradientEvaluationCount_le i ω).trans_eq (hfull i))

/-- A nonterminating corrected restart has infinite gradient-evaluation count. -/
theorem gradientEvaluationCount_eq_top
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) (h_count : restart.attemptCount ω = ⊤) :
    restart.gradientEvaluationCount ω = ⊤ := by
  -- The gradient counter uses the same infinite accumulated-cost branch.
  exact restart.accumulatedCost_eq_top restart.attemptGradientEvaluationCount ω h_count

/-- The corrected restart constraint counter is twice the total transition count. -/
theorem constraintEvaluationCount_eq_two_mul_totalIterations
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) :
    restart.constraintEvaluationCount ω = 2 * restart.totalIterations ω := by
  -- This counter charges the base and SOC constraint evaluations.
  rfl

/-- The corrected restart Jacobian counter is twice the total transition count. -/
theorem jacobianEvaluationCount_eq_two_mul_totalIterations
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) :
    restart.jacobianEvaluationCount ω = 2 * restart.totalIterations ω := by
  -- This counter charges the base and SOC Jacobian evaluations.
  rfl

/-- The corrected restart primal-solve counter equals the total transition count. -/
theorem primalSolveCount_eq_totalIterations
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) :
    restart.primalSolveCount ω = restart.totalIterations ω := by
  -- This counter is an alias for the executed-transition count.
  rfl

/-- The corrected restart correction-solve counter equals the total transition count. -/
theorem correctionSolveCount_eq_totalIterations
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) :
    restart.correctionSolveCount ω = restart.totalIterations ω := by
  -- This counter is an alias for the executed-transition count.
  rfl

/-- The prescribed membership-test cost model equals the corrected transition count. -/
theorem membershipTestCount_eq_totalIterations
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) :
    restart.membershipTestCount ω = restart.totalIterations ω := by
  rfl

/-- The prescribed membership-test cost is bounded by the horizon times the number of attempted corrected runs. -/
theorem membershipTestCount_le_attemptCount_mul
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) :
    restart.membershipTestCount ω ≤ restart.attemptCount ω * K := by
  rw [membershipTestCount_eq_totalIterations]
  exact restart.totalIterations_le_attemptCount_mul ω

/-- A nonterminating corrected restart has infinite prescribed membership-test
cost in the prescribed cost model. -/
theorem membershipTestCount_eq_top
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (ω : Ω) (h_count : restart.attemptCount ω = ⊤) :
    restart.membershipTestCount ω = ⊤ := by
  rw [membershipTestCount_eq_totalIterations]
  exact restart.totalIterations_eq_top ω h_count

/-- The fixed-horizon expected prescribed membership-test cost
equals the expected corrected transition count. -/
theorem expectedMembershipTestCount_eq_expectedTotalIterations
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X) :
    (∫⁻ ω, (restart.membershipTestCount ω : ℝ≥0∞) ∂ℙ) =
      ∫⁻ ω, (restart.totalIterations ω : ℝ≥0∞) ∂ℙ := by
  simp only [membershipTestCount_eq_totalIterations]

/-- Any fixed-horizon expected transition-count bound transfers
to the prescribed membership-test cost. -/
theorem expectedMembershipTestCount_le_of_expectedTotalIterations_le
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (bound : ℝ≥0∞)
    (hbound : (∫⁻ ω, (restart.totalIterations ω : ℝ≥0∞) ∂ℙ) ≤ bound) :
    (∫⁻ ω, (restart.membershipTestCount ω : ℝ≥0∞) ∂ℙ) ≤ bound := by
  rw [expectedMembershipTestCount_eq_expectedTotalIterations]
  exact hbound

/-- The expected prescribed membership-test cost is bounded by
the horizon times the expected number of corrected attempts. -/
theorem expectedMembershipTestCount_le_attemptCount_mul
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X) :
    (∫⁻ ω, (restart.membershipTestCount ω : ℝ≥0∞) ∂ℙ) ≤
      (∫⁻ ω, (restart.attemptCount ω : ℝ≥0∞) ∂ℙ) * K := by
  have hpointwise (ω : Ω) :
      (restart.membershipTestCount ω : ℝ≥0∞) ≤
        (restart.attemptCount ω : ℝ≥0∞) * K := by
    simpa only [ENat.toENNReal_mul, ENat.toENNReal_coe] using
      ENat.toENNReal_mono (restart.membershipTestCount_le_attemptCount_mul ω)
  calc
    (∫⁻ ω, (restart.membershipTestCount ω : ℝ≥0∞) ∂ℙ) ≤
        ∫⁻ ω, (restart.attemptCount ω : ℝ≥0∞) * K ∂ℙ :=
      lintegral_mono hpointwise
    _ = (∫⁻ ω, (restart.attemptCount ω : ℝ≥0∞) ∂ℙ) * K := by
      exact lintegral_mul_const' (K : ℝ≥0∞)
        (fun ω ↦ (restart.attemptCount ω : ℝ≥0∞)) (ENNReal.natCast_ne_top K)

/-- The safeguarded `ε`-schedule expected membership-test cost
is pointwise identical to its expected corrected transition count. -/
theorem expectedMembershipTestCount_schedule_eq_expectedTotalIterations
    (confidence : ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (restart : ∀ ε : ℝ≥0, SafeguardedRestart h oracle ℙ x₀ multiplier₀ params
      (safeguardedIterationBudget h oracle params confidence ε)
      (safeguardedIterationBudget_ge_two h oracle params confidence ε) X) :
    (fun ε : ℝ≥0 ↦ ENNReal.toReal
      (∫⁻ ω, ((restart ε).membershipTestCount ω : ℝ≥0∞) ∂ℙ)) =
      fun ε : ℝ≥0 ↦ ENNReal.toReal
        (∫⁻ ω, ((restart ε).totalIterations ω : ℝ≥0∞) ∂ℙ) := by
  funext ε
  rw [expectedMembershipTestCount_eq_expectedTotalIterations]

/-- An expected corrected-transition Big-O estimate along the safeguarded
`ε`-schedule transfers to the prescribed membership-test cost. -/
theorem expectedMembershipTestCount_isBigO_of_totalIterations
    (confidence : ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (restart : ∀ ε : ℝ≥0, SafeguardedRestart h oracle ℙ x₀ multiplier₀ params
      (safeguardedIterationBudget h oracle params confidence ε)
      (safeguardedIterationBudget_ge_two h oracle params confidence ε) X)
    (rate : ℝ≥0 → ℝ)
    (h_total : (fun ε : ℝ≥0 ↦ ENNReal.toReal
      (∫⁻ ω, ((restart ε).totalIterations ω : ℝ≥0∞) ∂ℙ))
        =O[nhdsWithin 0 (Set.Ioi 0)] rate) :
    (fun ε : ℝ≥0 ↦ ENNReal.toReal
      (∫⁻ ω, ((restart ε).membershipTestCount ω : ℝ≥0∞) ∂ℙ))
        =O[nhdsWithin 0 (Set.Ioi 0)] rate := by
  rw [expectedMembershipTestCount_schedule_eq_expectedTotalIterations confidence X restart]
  exact h_total

section

open StochasticRun.Localization

/-- A pointwise corrected per-attempt budget controls
the expected accumulated extended-natural cost. -/
private lemma lintegralCost_le_attemptCount_mul
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (cost : Ω → ℕ∞) (budget : ℕ)
    (hcost : ∀ omega, cost omega ≤ restart.attemptCount omega * budget) :
    ∫⁻ omega, (cost omega : ℝ≥0∞) ∂ℙ ≤
      (∫⁻ omega, (restart.attemptCount omega : ℝ≥0∞) ∂ℙ) * budget := by
  -- Coerce the accounting inequality and extract the finite constant.
  have hcoerced (omega : Ω) :
      (cost omega : ℝ≥0∞) ≤
        (restart.attemptCount omega : ℝ≥0∞) * budget := by
    simpa only [ENat.toENNReal_mul, ENat.toENNReal_coe] using
      ENat.toENNReal_mono (hcost omega)
  calc
    (∫⁻ omega, (cost omega : ℝ≥0∞) ∂ℙ) ≤
        ∫⁻ omega, (restart.attemptCount omega : ℝ≥0∞) * budget ∂ℙ :=
      lintegral_mono hcoerced
    _ = (∫⁻ omega, (restart.attemptCount omega : ℝ≥0∞) ∂ℙ) * budget := by
      rw [lintegral_mul_const']
      exact ENNReal.natCast_ne_top budget

/-- Coercion of a finite natural cost commutes with
the positive-denominator geometric expected-attempt factor. -/
private lemma geometricBudget_ofReal
    (confidence : ℝ) (confidence_lt_one : confidence < 1) (budget : ℕ) :
    ENNReal.ofReal (1 / (1 - confidence)) * budget =
      ENNReal.ofReal ((budget : ℝ) / (1 - confidence)) := by
  -- Move the finite budget into `ofReal` and commute the real factors.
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

/-- A deterministic corrected per-attempt budget
inherits the geometric expected-attempt factor. -/
theorem expectedCost_le_of_le_attemptCount_mul
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (confidence : ℝ) (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (h_region : RegionCondition h oracle params confidence X)
    (cost : Ω → ℕ∞) (budget : ℕ)
    (hcost : ∀ omega, cost omega ≤ restart.attemptCount omega * budget) :
    ∫⁻ omega, (cost omega : ℝ≥0∞) ∂ℙ ≤
      ENNReal.ofReal ((budget : ℝ) / (1 - confidence)) := by
  -- Transfer the pointwise budget and insert the geometric attempt estimate.
  calc
    (∫⁻ omega, (cost omega : ℝ≥0∞) ∂ℙ) ≤
        (∫⁻ omega, (restart.attemptCount omega : ℝ≥0∞) ∂ℙ) * budget :=
      lintegralCost_le_attemptCount_mul restart cost budget hcost
    _ ≤ ENNReal.ofReal (1 / (1 - confidence)) * budget :=
      mul_le_mul_left (expectedAttemptCount_le confidence confidence_pos
        confidence_lt_one hX initial_mem restart h_region) budget
    _ = ENNReal.ofReal ((budget : ℝ) / (1 - confidence)) :=
      geometricBudget_ofReal confidence confidence_lt_one budget

/-- Expected corrected executed iterations are at
most the horizon times the geometric expected-attempt factor. -/
theorem expectedTotalIterations_le
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (confidence : ℝ) (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (h_region : RegionCondition h oracle params confidence X) :
    ∫⁻ omega, (restart.totalIterations omega : ℝ≥0∞) ∂ℙ ≤
      ENNReal.ofReal ((K : ℝ) / (1 - confidence)) := by
  -- Apply the generic cost transfer to the public corrected iteration bound.
  exact expectedCost_le_of_le_attemptCount_mul confidence confidence_pos confidence_lt_one hX initial_mem
    restart h_region restart.totalIterations K restart.totalIterations_le_attemptCount_mul

end

end SafeguardedRestart

end LALM.Correction

end

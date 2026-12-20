/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedSchedule
import Mathlib.Tactic.Positivity

/-!
# First-exit control for finite stochastic attempts

The multiplier bound controls the constraint norm at the first exit by twice
the multiplier bound divided by the penalty. Since the localization set
contains the objective-feasibility sublevel, an endpoint that exits must exceed
the objective threshold. A pathwise upper bound on that endpoint's objective
then forces the accumulated squared gradient error above the scheduled
allowance divided by the positive confidence parameter.

With the prescribed step and error budgets and the stopped SPIDER moment
recursion, this implication gives survival through the horizon with
probability at least `1 - confidence`.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace LALM.FiniteStopped.StoppedAttemptAnalysis

universe u v

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : LALM.Parameters h x₀ multiplier₀}
variable {Q B b : ℕ+} {confidence : ℝ} {K : ℕ}
variable {X : Set (EuclideanSpace ℝ (Fin n))}
variable {attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X}

open LALM.StochasticRun.Localization

/-- The active-prefix multiplier invariant bounds the constraint norm at the
retained first-exit point by twice the multiplier bound divided by the penalty. -/
theorem firstExitPointOfFailure_constraint_norm_le
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (invariant : FiniteStoppedPrefixInvariant attempt)
    (omega : Ω) (hfailure : omega ∉ attempt.successEvent) :
    ‖c (firstExitPointOfFailure attempt omega hfailure)‖ ≤
      2 * (params.multiplierBound : ℝ) / params.rho := by
  have hrho : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  apply (le_div_iff₀' hrho).2
  simpa only [firstExitPointOfFailure] using
    firstExitEndpoint_constraint_norm_le attempt invariant omega hfailure

/-- The localization hypothesis of a finite stopped attempt places its initial
potential above the uniform Lyapunov lower bound. -/
theorem initialPotentialGap_nonneg_of_stoppedAttempt
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) :
    0 ≤ LALM.Base.initialPotentialBound h params -
      LALM.lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho :=
  LALM.Base.initialPotentialGap_nonneg_of_mem_region h params
    (attempt.region_condition.thickening_subset
      (Metric.self_subset_cthickening X attempt.initial_mem))

/-- The initial step allowance of a finite stopped attempt is strictly positive
because its initial point lies in the regularity region. -/
theorem initialStepBound_pos_of_stoppedAttempt
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) :
    0 < LALM.Base.initialStepBound h params :=
  LALM.Base.initialStepBound_pos_of_mem_region h params
    (attempt.region_condition.thickening_subset
      (Metric.self_subset_cthickening X attempt.initial_mem))

/-- The scheduled estimator-error allowance of a finite stopped attempt is
strictly positive, including when the oracle noise bound vanishes. -/
theorem errorAverageConstant_pos_of_stoppedAttempt
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) :
    0 < LALM.StochasticComplexity.errorAverageConstant oracle.noiseLevel
      (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params) := by
  have hinitial := initialStepBound_pos_of_stoppedAttempt attempt
  have hcoefficient := errorStepConstant_pos h params
  rw [LALM.StochasticComplexity.errorAverageConstant_def]
  positivity

/-- The first-exit objective estimate for a finite stopped path bounds the
objective at the retained endpoint by the deterministic objective bound plus
twice the Lyapunov error coefficient times the actual stopped error energy. -/
structure FiniteStoppedObjectiveExitBound
    (path : FiniteStoppedPath attempt) : Prop where
  /-- At a failed endpoint, the objective is controlled by the deterministic
  bound and the actual stopped estimator-error energy. -/
  objective_le :
    ∀ (omega : Ω) (hfailure : omega ∉ attempt.successEvent),
      f (firstExitPointOfFailure attempt omega hfailure) ≤
        LALM.Base.deterministicObjectiveBound h params +
          2 * LALM.Base.lyapunovErrorConstant h params *
            pathwiseGradientErrorEnergy attempt omega

/-- The failed-endpoint objective and feasibility estimates force the error
energy above the scheduled allowance divided by positive confidence. -/
@[expose] noncomputable def FiniteStoppedObjectiveExitBound.toExitControl
    {path : FiniteStoppedPath attempt} (objective : FiniteStoppedObjectiveExitBound path)
    (confidence_pos : 0 < confidence) : FiniteStoppedExitControl path where
  threshold := LALM.StochasticComplexity.errorAverageConstant oracle.noiseLevel
    (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params) / confidence
  threshold_pos := div_pos (errorAverageConstant_pos_of_stoppedAttempt attempt) confidence_pos
  exit_implies_energy_gt := by
    intro omega hfailure
    have houtside : firstExitPointOfFailure attempt omega hfailure ∉ X :=
      StoppedAttempt.firstExitEndpoint_point_not_mem_of_failure attempt omega hfailure
    have hconstraint :=
      firstExitPointOfFailure_constraint_norm_le attempt path.invariant omega hfailure
    have hobjectiveLower :
        objectiveBound h oracle params confidence <
          f (firstExitPointOfFailure attempt omega hfailure) := by
      apply lt_of_not_ge
      intro hobjective
      exact houtside (attempt.region_condition.sublevel_subset
        ((mem_sublevel h oracle params confidence _).2 ⟨hobjective, hconstraint⟩))
    have hobjectiveUpper := objective.objective_le omega hfailure
    have hcoefficientPos : 0 < 2 * LALM.Base.lyapunovErrorConstant h params :=
      mul_pos (by positivity) (LALM.Base.lyapunovErrorConstant_pos h params)
    rw [objectiveBound_def, mul_div_assoc] at hobjectiveLower
    apply lt_of_mul_lt_mul_left _ hcoefficientPos.le
    exact (add_lt_add_iff_left _).mp (hobjectiveLower.trans_le hobjectiveUpper)

/-- The exit control constructed from a first-exit objective estimate uses the
scheduled estimator-error allowance divided by confidence as its threshold. -/
theorem FiniteStoppedObjectiveExitBound.toExitControl_threshold
    {path : FiniteStoppedPath attempt} (objective : FiniteStoppedObjectiveExitBound path)
    (confidence_pos : 0 < confidence) :
    (objective.toExitControl confidence_pos).threshold =
      LALM.StochasticComplexity.errorAverageConstant oracle.noiseLevel
        (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params) /
          confidence := rfl

/-- A first-exit objective estimate and positive confidence yield an exit
control at the scheduled estimator-error allowance divided by confidence. -/
theorem finiteStoppedExitControl_exists_of_objectiveExitBound
    (path : FiniteStoppedPath attempt)
    (objective : FiniteStoppedObjectiveExitBound path)
    (confidence_pos : 0 < confidence) :
    ∃ control : FiniteStoppedExitControl path,
      control.threshold =
        LALM.StochasticComplexity.errorAverageConstant oracle.noiseLevel
          (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params) /
            confidence :=
  ⟨objective.toExitControl confidence_pos, objective.toExitControl_threshold confidence_pos⟩

/-- With the prescribed budgets, stopped SPIDER recursion and first-exit
objective estimate, the finite scheduled attempt survives the horizon with
probability at least `ENNReal.ofReal (1 - confidence)`. -/
theorem scheduledSuccessProbability_of_objectiveExitBound
    (attempt : SPIDER.StoppedScheduledAttempt h oracle P x₀ multiplier₀ params confidence K X)
    (hK : 2 ≤ K) (confidence_pos : 0 < confidence)
    (path : FiniteStoppedPath attempt)
    (recursion : FiniteStoppedSPIDERRecursion attempt)
    (budget_eq : path.baseStepBudget = LALM.Base.initialStepBound h params)
    (coefficient_eq : path.errorStepCoefficient = LALM.Base.errorStepConstant h params)
    (objective : FiniteStoppedObjectiveExitBound path) :
    ENNReal.ofReal (1 - confidence) ≤ P (attempt.successEvent) := by
  obtain ⟨control, hthreshold⟩ :=
    finiteStoppedExitControl_exists_of_objectiveExitBound path objective confidence_pos
  exact finiteStoppedScheduledSuccessProbability attempt hK confidence_pos
    path recursion budget_eq coefficient_eq control hthreshold

end LALM.FiniteStopped.StoppedAttemptAnalysis

end

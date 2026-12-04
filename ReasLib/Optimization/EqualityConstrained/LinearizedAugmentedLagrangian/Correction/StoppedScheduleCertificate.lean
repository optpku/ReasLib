module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedSchedule
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedOutput

/-!
# Certificates for stopped correction schedules

A finite corrected SPIDER schedule with horizon at least two admits a stopped-attempt
certificate when its path budget, estimator-error coefficient, and exit threshold satisfy
the prescribed bounds. The certificate bounds the success-restricted squared KKT residual
relative to the probability of success. A specialization uses the normalized stochastic
complexity scale when the numerator satisfies the corresponding mean-square bound.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace LALM.Correction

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
variable {params : Parameters h x₀ multiplier₀}

namespace StoppedAttemptAnalysis

variable {confidence : ℝ} {K : ℕ}
variable {X : Set (EuclideanSpace ℝ (Fin n))}

/-- For a finite corrected SPIDER schedule with horizon at least two and confidence in
`(0, 1)`, the prescribed path budget, error coefficient, and exit threshold give
a stopped-attempt certificate at the normalized scale of the success-restricted
residual numerator bound. -/
theorem StoppedAttemptCertificate.exists_of_schedule
    (attempt : SPIDER.Correction.StoppedScheduledAttempt h oracle P x₀ multiplier₀
      params confidence K X)
    (hK : 2 ≤ K) (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1)
    (path : FiniteStoppedPath attempt)
    (budget_eq : path.baseStepBudget = initialStepBound h params)
    (coefficient_eq : path.errorStepCoefficient = errorStepConstant h params)
    (control : FiniteStoppedExitControl attempt)
    (threshold_eq : control.threshold =
      errorAverageConstant h oracle params / confidence)
    (residualNumeratorBound : ℝ)
    (residualNumerator_le : successRestrictedResidualNumerator attempt hK ≤
      ENNReal.ofReal (residualNumeratorBound / ((K : ℝ) - 1))) :
    ∃ certificate : StoppedAttemptCertificate attempt hK,
      certificate.residualPerSuccessBound =
        normalizedResidualScale residualNumeratorBound confidence K := by
  have hprobability := scheduledSuccessProbability attempt hK
    confidence_pos path budget_eq coefficient_eq control threshold_eq
  exact StoppedAttemptCertificate.exists_of_probability_and_residual attempt hK
    confidence_lt_one hprobability residualNumeratorBound residualNumerator_le

/-- A finite corrected SPIDER schedule with horizon at least two, confidence in
`(0, 1)`, and the prescribed path and exit controls admits a stopped-attempt
certificate at the normalized stochastic complexity scale when the success-restricted
residual numerator is at most the stochastic complexity constant divided by `K - 1`. -/
theorem StoppedAttemptCertificate.exists_of_schedule_complexity
    (attempt : SPIDER.Correction.StoppedScheduledAttempt h oracle P x₀ multiplier₀
      params confidence K X)
    (hK : 2 ≤ K) (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1)
    (path : FiniteStoppedPath attempt)
    (budget_eq : path.baseStepBudget = initialStepBound h params)
    (coefficient_eq : path.errorStepCoefficient = errorStepConstant h params)
    (control : FiniteStoppedExitControl attempt)
    (threshold_eq : control.threshold =
      errorAverageConstant h oracle params / confidence)
    (residualNumerator_le : successRestrictedResidualNumerator attempt hK ≤
      ENNReal.ofReal
        (stochasticComplexityConstant h oracle params / ((K : ℝ) - 1))) :
    ∃ certificate : StoppedAttemptCertificate attempt hK,
      certificate.residualPerSuccessBound =
        normalizedResidualScale (stochasticComplexityConstant h oracle params)
          confidence K := by
  exact StoppedAttemptCertificate.exists_of_schedule attempt hK confidence_pos
    confidence_lt_one path budget_eq coefficient_eq control threshold_eq
    (stochasticComplexityConstant h oracle params) residualNumerator_le

end StoppedAttemptAnalysis

end LALM.Correction

end

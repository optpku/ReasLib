module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedOutput
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedRestartCost

/-!
# Certified stopped restarts of the corrected method

A certified restart attaches a finite analytic certificate to each
stopped corrected attempt. The certificate gives a lower bound on the
probability of acceptance and bounds the squared KKT residual integrated
over the accepted event.

The attempt count has a geometric tail and the restart terminates almost
surely under the measurable localization and confidence assumptions.
The bounds on expected work cover active iterations, derivative
evaluations, primal and correction solves, and localization tests.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace LALM.Correction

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
variable {params : Parameters h x₀ multiplier₀}
variable {confidence : ℝ} {K : ℕ}
variable {X : Set (EuclideanSpace ℝ (Fin n))} {hK : 2 ≤ K}

open StoppedAttemptAnalysis

/-- A certified stopped safeguarded restart pairs a finite absorbing restart
with a finite analytic certificate for each attempt. -/
structure CertifiedStoppedSafeguardedRestart where
  /-- The finite absorbing restart whose attempts and selectors are independent. -/
  restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
    (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
    (confidence := confidence) (K := K) (hK := hK) (X := X)
  /-- The finite analytic certificate attached to each stopped attempt. -/
  certificate : ∀ i,
    StoppedAttemptCertificate (restart.attempt i) hK

namespace CertifiedStoppedSafeguardedRestart

/-- Pair a stopped restart with the supplied indexed family of finite attempt
certificates. -/
@[expose] def ofRestart
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (certificate : ∀ i, StoppedAttemptCertificate (restart.attempt i) hK) :
    CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X) :=
  { restart, certificate }

/-- Retrieve the finite analytic certificate for the attempt at index `i`. -/
@[expose] def attemptCertificate
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := ℙ) (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X)) (i : ℕ) :
    StoppedAttemptCertificate (certified.restart.attempt i) hK :=
  certified.certificate i

/-- The analysis success event of attempt `i` has probability at least
`ENNReal.ofReal (1 - confidence)` by its finite certificate. -/
theorem attempt_analysisSuccessProbability_lower
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := ℙ) (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X)) (i : ℕ) :
    ENNReal.ofReal (1 - confidence) ≤
      ℙ (StoppedAttemptAnalysis.successEvent (certified.restart.attempt i)) :=
  (certified.certificate i).successProbability_lower

/-- The restart success event of attempt `i` has probability at least
`ENNReal.ofReal (1 - confidence)` because it agrees with the analysis success event. -/
theorem attempt_successProbability_lower
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := ℙ) (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X)) (i : ℕ) :
    ENNReal.ofReal (1 - confidence) ≤
      ℙ (StoppedSafeguardedRestart.successEvent certified.restart i) := by
  rw [StoppedSafeguardedRestart.successEvent_eq_attempt_success certified.restart i]
  rw [← StoppedAttemptAnalysis.successEvent_eq_stoppedAttempt]
  exact certified.attempt_analysisSuccessProbability_lower i

/-- The success-restricted residual numerator of attempt `i` is bounded by the
probability of its analysis success event times its certified residual scale. -/
theorem attempt_restrictedResidual_le
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := ℙ) (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X)) (i : ℕ) :
    successRestrictedResidualNumerator (certified.restart.attempt i) hK ≤
      ℙ (StoppedAttemptAnalysis.successEvent (certified.restart.attempt i)) *
        (certified.certificate i).residualPerSuccessBound :=
  (certified.certificate i).successRestrictedResidual_le

/-- The probability that the one-based attempt count exceeds `t` is at most
`ENNReal.ofReal confidence ^ t` for a certified stopped restart with measurable localization set `X`
and `0 < confidence < 1`. -/
theorem attemptCount_tail_le
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := ℙ) (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (hX : MeasurableSet X) (t : ℕ) :
    ℙ {ω | (t : ℕ∞) <
      StoppedSafeguardedRestart.attemptCount certified.restart ω} ≤
      ENNReal.ofReal confidence ^ t :=
  StoppedSafeguardedRestart.attemptCount_tail_le certified.restart
    confidence_pos confidence_lt_one hX
    (fun i ↦ certified.attempt_successProbability_lower i) t

/-- The first accepted index is almost surely finite for a certified stopped restart with measurable localization set `X`
and `0 < confidence < 1`. -/
theorem terminatesAE
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := ℙ) (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (hX : MeasurableSet X) :
    ∀ᵐ omega ∂ℙ,
      StoppedSafeguardedRestart.firstAccepted certified.restart omega ≠ ⊤ :=
  StoppedSafeguardedRestart.terminatesAE certified.restart confidence_pos
    confidence_lt_one hX
    (fun i ↦ certified.attempt_successProbability_lower i)

/-- The expected one-based attempt count is at most `1 / (1 - confidence)`
for a certified stopped restart with measurable localization set `X`
and `0 < confidence < 1`. -/
theorem expectedAttemptCount_le
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := ℙ) (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (hX : MeasurableSet X) :
    ∫⁻ omega,
        (StoppedSafeguardedRestart.attemptCount certified.restart omega : ℝ≥0∞) ∂ℙ ≤
      ENNReal.ofReal (1 / (1 - confidence)) :=
  StoppedSafeguardedRestart.expectedAttemptCount_le certified.restart
    confidence_pos confidence_lt_one hX
    (fun i ↦ certified.attempt_successProbability_lower i)

/-- The expected active-transition count is at most `K / (1 - confidence)`
for a certified stopped restart with measurable localization set `X`
and `0 < confidence < 1`. -/
theorem expectedTotalIterations_le
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := ℙ) (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (hX : MeasurableSet X) :
    ∫⁻ omega,
        (StoppedSafeguardedRestart.totalIterations certified.restart omega : ℝ≥0∞) ∂ℙ ≤
      ENNReal.ofReal ((K : ℝ) / (1 - confidence)) :=
  StoppedSafeguardedRestart.expectedTotalIterations_le certified.restart
    confidence_pos confidence_lt_one hX
    (fun i ↦ certified.attempt_successProbability_lower i)

/-- The expected constraint evaluation count is at most `2 * K / (1 - confidence)`
for a certified stopped restart with measurable localization set `X`
and `0 < confidence < 1`. -/
theorem expectedConstraintEvaluationCount_le
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := ℙ) (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (hX : MeasurableSet X) :
    ∫⁻ omega,
        (StoppedSafeguardedRestart.constraintEvaluationCount
          certified.restart omega : ℝ≥0∞) ∂ℙ ≤
      ENNReal.ofReal (((2 * K : ℕ) : ℝ) / (1 - confidence)) :=
  StoppedSafeguardedRestart.expectedConstraintEvaluationCount_le
    certified.restart confidence_pos confidence_lt_one hX
    (fun i ↦ certified.attempt_successProbability_lower i)

/-- The expected Jacobian evaluation count is at most `2 * K / (1 - confidence)`
for a certified stopped restart with measurable localization set `X`
and `0 < confidence < 1`. -/
theorem expectedJacobianEvaluationCount_le
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := ℙ) (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (hX : MeasurableSet X) :
    ∫⁻ omega,
        (StoppedSafeguardedRestart.jacobianEvaluationCount
          certified.restart omega : ℝ≥0∞) ∂ℙ ≤
      ENNReal.ofReal (((2 * K : ℕ) : ℝ) / (1 - confidence)) :=
  StoppedSafeguardedRestart.expectedJacobianEvaluationCount_le
    certified.restart confidence_pos confidence_lt_one hX
    (fun i ↦ certified.attempt_successProbability_lower i)

/-- The expected primal solve count is at most `K / (1 - confidence)`
for a certified stopped restart with measurable localization set `X`
and `0 < confidence < 1`. -/
theorem expectedPrimalSolveCount_le
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := ℙ) (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (hX : MeasurableSet X) :
    ∫⁻ omega,
        (StoppedSafeguardedRestart.primalSolveCount
          certified.restart omega : ℝ≥0∞) ∂ℙ ≤
      ENNReal.ofReal ((K : ℝ) / (1 - confidence)) :=
  StoppedSafeguardedRestart.expectedPrimalSolveCount_le
    certified.restart confidence_pos confidence_lt_one hX
    (fun i ↦ certified.attempt_successProbability_lower i)

/-- The expected correction solve count is at most `K / (1 - confidence)`
for a certified stopped restart with measurable localization set `X`
and `0 < confidence < 1`. -/
theorem expectedCorrectionSolveCount_le
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := ℙ) (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (hX : MeasurableSet X) :
    ∫⁻ omega,
        (StoppedSafeguardedRestart.correctionSolveCount
          certified.restart omega : ℝ≥0∞) ∂ℙ ≤
      ENNReal.ofReal ((K : ℝ) / (1 - confidence)) :=
  StoppedSafeguardedRestart.expectedCorrectionSolveCount_le
    certified.restart confidence_pos confidence_lt_one hX
    (fun i ↦ certified.attempt_successProbability_lower i)

/-- The expected abstract membership-test count is at most `K / (1 - confidence)`
for a certified stopped restart with measurable localization set `X`
and `0 < confidence < 1`. -/
theorem expectedMembershipTestCount_le
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := ℙ) (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (hX : MeasurableSet X) :
    ∫⁻ omega,
        (StoppedSafeguardedRestart.membershipTestCount
          certified.restart omega : ℝ≥0∞) ∂ℙ ≤
      ENNReal.ofReal ((K : ℝ) / (1 - confidence)) :=
  StoppedSafeguardedRestart.expectedMembershipTestCount_le
    certified.restart confidence_pos confidence_lt_one hX
    (fun i ↦ certified.attempt_successProbability_lower i)

/-- The expected aggregate corrected SOC charge is at most
`7 * K / (1 - confidence)` for a certified stopped restart with measurable localization set `X`
and `0 < confidence < 1`. -/
theorem expectedSocOperationCount_le
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := ℙ) (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (hX : MeasurableSet X) :
    ∫⁻ omega,
        (StoppedSafeguardedRestart.socOperationCount
          certified.restart omega : ℝ≥0∞) ∂ℙ ≤
      ENNReal.ofReal (((7 * K : ℕ) : ℝ) / (1 - confidence)) :=
  StoppedSafeguardedRestart.expectedSocOperationCount_le certified.restart
    confidence_pos confidence_lt_one hX
    (fun i ↦ certified.attempt_successProbability_lower i)

/-- The expected gradient evaluation count is bounded by the SPIDER refresh and
inner-batch budget divided by `1 - confidence` for a certified stopped restart with measurable localization set `X`
and `0 < confidence < 1`. -/
theorem expectedGradientEvaluationCount_le
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := ℙ) (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (hX : MeasurableSet X) :
    ∫⁻ omega,
        (StoppedSafeguardedRestart.gradientEvaluationCount
          certified.restart omega : ℝ≥0∞) ∂ℙ ≤
      ENNReal.ofReal (((
        (K ⌈/⌉ (SPIDER.refreshPeriod K : ℕ)) *
            (SPIDER.refreshBatchSize K : ℕ) +
          2 * K * (SPIDER.Correction.innerBatchSize h oracle params K : ℕ) : ℕ) : ℝ) /
        (1 - confidence)) :=
  StoppedSafeguardedRestart.expectedGradientEvaluationCount_le
    certified.restart confidence_pos confidence_lt_one hX
    (fun i ↦ certified.attempt_successProbability_lower i)

end CertifiedStoppedSafeguardedRestart

end LALM.Correction

end

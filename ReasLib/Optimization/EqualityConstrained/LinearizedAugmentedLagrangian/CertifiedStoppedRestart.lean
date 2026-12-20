/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedOutput
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedRestartCost

/-!
# Certificates for finite stopped LALM restarts

A certified restart attaches a finite success and residual certificate to each
attempt. The certificates give success probability at least `1 - confidence` and
bound the success-restricted second moment of the independently selected residual.

For confidence in `(0, 1)`, the attempt count has a geometric tail and the restart
terminates almost surely. Expected active transitions and work are bounded by the
corresponding single-attempt budgets divided by `1 - confidence`. The work bounds
count stochastic gradients, constraints, Jacobians, base linear-system solves,
and localization membership tests.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace LALM.FiniteStopped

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
variable {confidence : ℝ} {K : ℕ}
variable {X : Set (EuclideanSpace ℝ (Fin n))} {hK : 2 ≤ K}

open StoppedAttemptAnalysis

/-- A certified finite stopped restart pairs a countable restart with a finite
analytic certificate for each of its attempts. -/
structure CertifiedStoppedSafeguardedRestart where
  /-- The countable family of finite stopped attempts and uniform selectors. -/
  restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (P := P)
    (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
    (confidence := confidence) (K := K) (hK := hK) (X := X)
  /-- The finite success and residual certificate of each attempt. -/
  certificate : ∀ i,
    FiniteStoppedCanonicalCertificate (restart.attempt i) hK

namespace CertifiedStoppedSafeguardedRestart

/-- Pair a stopped restart with the supplied indexed family of finite canonical
attempt certificates. -/
@[expose] def ofRestart
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (P := P)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (certificate : ∀ i,
      FiniteStoppedCanonicalCertificate (restart.attempt i) hK) :
    CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle) (P := P)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X) :=
  { restart, certificate }

/-- Certify each attempt of a finite stopped restart using its canonical
certificate when the confidence is in `(0, 1)`. -/
@[expose] noncomputable def canonical
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (P := P)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1) :
    CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle) (P := P)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X) :=
  { restart
    certificate := fun i ↦
      FiniteStoppedCanonicalCertificate.ofCanonicalAttempt (restart.attempt i) hK
        confidence_pos confidence_lt_one }

/-- Every attempt certificate in the canonical stopped restart has residual scale
equal to the nonnegative part of the stochastic complexity constant divided
by `(1 - confidence) * (K - 1)`. -/
theorem canonical_certificate_residualPerSuccessBound
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (P := P)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (i : ℕ) :
    FiniteStoppedCanonicalCertificate.residualPerSuccessBound
        ((canonical restart confidence_pos confidence_lt_one).certificate i) =
      Real.toNNReal
        (LALM.StochasticComplexity.complexityConstant
          (LALM.stochasticResidualConstant h params.delta params.beta
            params.rho params.multiplierBound)
          oracle.noiseLevel (LALM.Base.initialStepBound h params)
          (LALM.Base.errorStepConstant h params) /
          ((1 - confidence) * ((K : ℝ) - 1))) :=
  FiniteStoppedCanonicalCertificate.ofCanonicalAttempt_residualPerSuccessBound
    (restart.attempt i) hK confidence_pos confidence_lt_one

/-- Retrieve the finite certificate attached to attempt `i` of a certified restart. -/
@[expose] def attemptCertificate
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (P := P) (x₀ := x₀) (multiplier₀ := multiplier₀)
      (params := params) (confidence := confidence) (K := K) (hK := hK)
      (X := X)) (i : ℕ) :
    FiniteStoppedCanonicalCertificate (certified.restart.attempt i) hK :=
  certified.certificate i

/-- Each certified finite attempt succeeds with probability at least
`1 - confidence`. -/
theorem attempt_successProbability_lower
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (P := P) (x₀ := x₀) (multiplier₀ := multiplier₀)
      (params := params) (confidence := confidence) (K := K) (hK := hK)
      (X := X)) (i : ℕ) :
    ENNReal.ofReal (1 - confidence) ≤
      P (StoppedSafeguardedRestart.successEvent certified.restart i) := by
  rw [StoppedSafeguardedRestart.successEvent_eq_attempt_success]
  exact (certified.certificate i).successProbability_lower

/-- For a certified attempt, the independent uniform output law gives a
success-restricted squared residual numerator bounded by the success
probability times the attached residual scale. -/
theorem attempt_uniformSuccessResidualNumerator_le
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (P := P) (x₀ := x₀) (multiplier₀ := multiplier₀)
      (params := params) (confidence := confidence) (K := K) (hK := hK)
      (X := X)) (i : ℕ) :
    canonicalUniformSuccessResidualNumerator (certified.restart.attempt i) hK ≤
      P (StoppedSafeguardedRestart.successEvent certified.restart i) *
        ((certified.certificate i).residualPerSuccessBound : ℝ≥0∞) := by
  rw [StoppedSafeguardedRestart.successEvent_eq_attempt_success]
  exact (certified.certificate i).uniformSuccessResidualNumerator_le
    (finiteStoppedPrefixInvariant (certified.restart.attempt i))

/-- For confidence in `(0, 1)`, the one-based attempt count of a certified finite
stopped restart has tail probability at most `confidence ^ t` at threshold `t`. -/
theorem attemptCount_tail_le
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (P := P) (x₀ := x₀) (multiplier₀ := multiplier₀)
      (params := params) (confidence := confidence) (K := K) (hK := hK)
      (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (t : ℕ) :
    P {omega | (t : ℕ∞) <
      StoppedSafeguardedRestart.attemptCount certified.restart omega} ≤
      ENNReal.ofReal confidence ^ t :=
  StoppedSafeguardedRestart.attemptCount_tail_le certified.restart
    confidence_pos confidence_lt_one
    (fun i ↦ certified.attempt_successProbability_lower i) t

/-- A certified finite stopped restart with confidence in `(0, 1)` terminates
almost surely. -/
theorem terminatesAE
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (P := P) (x₀ := x₀) (multiplier₀ := multiplier₀)
      (params := params) (confidence := confidence) (K := K) (hK := hK)
      (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1) :
    ∀ᵐ omega ∂P,
      StoppedSafeguardedRestart.firstAccepted certified.restart omega ≠ ⊤ :=
  StoppedSafeguardedRestart.terminatesAE certified.restart confidence_pos
    confidence_lt_one
    (fun i ↦ certified.attempt_successProbability_lower i)

/-- The expected one-based attempt count of a certified finite stopped restart
with confidence in `(0, 1)` is at most `1 / (1 - confidence)`. -/
theorem expectedAttemptCount_le
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (P := P) (x₀ := x₀) (multiplier₀ := multiplier₀)
      (params := params) (confidence := confidence) (K := K) (hK := hK)
      (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1) :
    ∫⁻ omega,
        (StoppedSafeguardedRestart.attemptCount certified.restart omega : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal (1 / (1 - confidence)) :=
  StoppedSafeguardedRestart.expectedAttemptCount_le certified.restart
    confidence_pos confidence_lt_one
    (fun i ↦ certified.attempt_successProbability_lower i)

/-- For confidence in `(0, 1)`, the expected number of active transitions of a
certified restart is at most `K / (1 - confidence)`. -/
theorem expectedTotalIterations_le
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (P := P) (x₀ := x₀) (multiplier₀ := multiplier₀)
      (params := params) (confidence := confidence) (K := K) (hK := hK)
      (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1) :
    ∫⁻ omega,
        (StoppedSafeguardedRestart.totalIterations certified.restart omega : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal ((K : ℝ) / (1 - confidence)) :=
  StoppedSafeguardedRestart.expectedTotalIterations_le certified.restart
    confidence_pos confidence_lt_one
    (fun i ↦ certified.attempt_successProbability_lower i)

/-- For confidence in `(0, 1)`, the expected stochastic-gradient work of a
certified restart is at most the SPIDER budget `⌈K/Q⌉ B + 2 K b` divided by
`1 - confidence`. -/
theorem expectedGradientEvaluationCount_le
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (P := P) (x₀ := x₀) (multiplier₀ := multiplier₀)
      (params := params) (confidence := confidence) (K := K) (hK := hK)
      (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1) :
    ∫⁻ omega,
        (StoppedSafeguardedRestart.gradientEvaluationCount
          certified.restart omega : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal (((
        (K ⌈/⌉ (SPIDER.refreshPeriod K : ℕ)) *
            (SPIDER.refreshBatchSize K : ℕ) +
          2 * K * (SPIDER.roundedInnerBatchSize (LALM.Base.errorStepConstant h params)
              oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℕ) : ℕ) : ℝ) /
        (1 - confidence)) :=
  StoppedSafeguardedRestart.expectedGradientEvaluationCount_le
    certified.restart confidence_pos confidence_lt_one
    (fun i ↦ certified.attempt_successProbability_lower i)

/-- The expected number of deterministic constraint evaluations of a certified
restart with confidence in `(0, 1)` is at most `K / (1 - confidence)`. -/
theorem expectedConstraintEvaluationCount_le
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (P := P) (x₀ := x₀) (multiplier₀ := multiplier₀)
      (params := params) (confidence := confidence) (K := K) (hK := hK)
      (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1) :
    ∫⁻ omega,
        (StoppedSafeguardedRestart.constraintEvaluationCount
          certified.restart omega : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal ((K : ℝ) / (1 - confidence)) :=
  StoppedSafeguardedRestart.expectedConstraintEvaluationCount_le
    certified.restart confidence_pos confidence_lt_one
    (fun i ↦ certified.attempt_successProbability_lower i)

/-- The expected number of deterministic Jacobian evaluations of a certified
restart with confidence in `(0, 1)` is at most `K / (1 - confidence)`. -/
theorem expectedJacobianEvaluationCount_le
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (P := P) (x₀ := x₀) (multiplier₀ := multiplier₀)
      (params := params) (confidence := confidence) (K := K) (hK := hK)
      (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1) :
    ∫⁻ omega,
        (StoppedSafeguardedRestart.jacobianEvaluationCount
          certified.restart omega : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal ((K : ℝ) / (1 - confidence)) :=
  StoppedSafeguardedRestart.expectedJacobianEvaluationCount_le
    certified.restart confidence_pos confidence_lt_one
    (fun i ↦ certified.attempt_successProbability_lower i)

/-- The expected number of exact base linear-system solves of a certified
restart with confidence in `(0, 1)` is at most `K / (1 - confidence)`. -/
theorem expectedLinearSystemSolveCount_le
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (P := P) (x₀ := x₀) (multiplier₀ := multiplier₀)
      (params := params) (confidence := confidence) (K := K) (hK := hK)
      (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1) :
    ∫⁻ omega,
        (StoppedSafeguardedRestart.linearSystemSolveCount
          certified.restart omega : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal ((K : ℝ) / (1 - confidence)) :=
  StoppedSafeguardedRestart.expectedLinearSystemSolveCount_le
    certified.restart confidence_pos confidence_lt_one
    (fun i ↦ certified.attempt_successProbability_lower i)

/-- The expected number of exact-real localization membership tests of a
certified restart with confidence in `(0, 1)` is at most `K / (1 - confidence)`. -/
theorem expectedMembershipTestCount_le
    (certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (P := P) (x₀ := x₀) (multiplier₀ := multiplier₀)
      (params := params) (confidence := confidence) (K := K) (hK := hK)
      (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1) :
    ∫⁻ omega,
        (StoppedSafeguardedRestart.membershipTestCount
          certified.restart omega : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal ((K : ℝ) / (1 - confidence)) :=
  StoppedSafeguardedRestart.expectedMembershipTestCount_le
    certified.restart confidence_pos confidence_lt_one
    (fun i ↦ certified.attempt_successProbability_lower i)

end CertifiedStoppedSafeguardedRestart

end LALM.FiniteStopped

end

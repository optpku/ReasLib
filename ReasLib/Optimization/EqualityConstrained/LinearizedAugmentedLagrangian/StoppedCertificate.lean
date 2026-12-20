/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedResidual
import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedPathConstruction
import Mathlib.Tactic.FieldSimp

/-!
# Residual certificates for finite stopped attempts

The stopped residual numerator averages the expected squared KKT residual
energy over the uniform output range of size `K - 1`. Restricting the integral
to the success event can only decrease this numerator. The scheduled SPIDER
estimates bound it by the stochastic complexity constant divided by `K - 1`.

A certificate records survival probability at least `1 - confidence` and a
bound on the success-restricted numerator per unit of success probability.
For the canonical scheduled attempt, the bound is the nonnegative part of
the complexity constant divided by `(1 - confidence) * (K - 1)`.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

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
variable {confidence : ℝ} {K : ℕ}
variable {X : Set (EuclideanSpace ℝ (Fin n))}

open LALM.FiniteStopped

/-- The Bochner integral of the stopped-prefix residual energy, divided by the size
of the uniform output range `1, ..., K - 1` and converted to an extended
nonnegative real. -/
@[expose] noncomputable def canonicalResidualNumerator
    (attempt : SPIDER.StoppedScheduledAttempt h oracle P x₀ multiplier₀
      params confidence K X) : ℝ≥0∞ :=
  ENNReal.ofReal
    ((∫ omega, canonicalPathwiseResidualEnergy attempt omega ∂P) /
      ((K : ℝ) - 1))

/-- The normalized stopped residual energy restricted to the successful event.
The success indicator is applied before integrating out the uniform output
range `1, ..., K - 1`. -/
@[expose] noncomputable def canonicalSuccessRestrictedResidualNumerator
    (attempt : SPIDER.StoppedScheduledAttempt h oracle P x₀ multiplier₀
      params confidence K X) : ℝ≥0∞ :=
  ENNReal.ofReal
    ((∫ omega, attempt.successEvent.indicator
        (canonicalPathwiseResidualEnergy attempt) omega ∂P) /
      ((K : ℝ) - 1))

/-- For an integrable stopped residual energy and a horizon of at least two,
restricting to the success event can only decrease the normalized residual
numerator. -/
theorem canonicalSuccessRestrictedResidualNumerator_le
    (attempt : SPIDER.StoppedScheduledAttempt h oracle P x₀ multiplier₀
      params confidence K X)
    (hK : 2 ≤ K)
    (hintegrable : Integrable (canonicalPathwiseResidualEnergy attempt) P) :
    canonicalSuccessRestrictedResidualNumerator attempt ≤
      canonicalResidualNumerator attempt := by
  have hKreal : 0 < (K : ℝ) - 1 := by
    have hKnat : 1 < K := by omega
    exact sub_pos.mpr (by exact_mod_cast hKnat)
  have hrestricted : Integrable (attempt.successEvent.indicator
      (canonicalPathwiseResidualEnergy attempt)) P :=
    hintegrable.indicator
      (LALM.FiniteStopped.StoppedAttempt.measurableSet_successEvent attempt)
  have hpoint (omega : Ω) :
      attempt.successEvent.indicator
          (canonicalPathwiseResidualEnergy attempt) omega ≤
        canonicalPathwiseResidualEnergy attempt omega := by
    by_cases hsuccess : omega ∈ attempt.successEvent
    · simp only [Set.indicator_of_mem hsuccess]
      exact le_rfl
    · simp only [Set.indicator_of_notMem hsuccess]
      exact canonicalPathwiseResidualEnergy_nonneg attempt omega
  have hintegral :
      (∫ omega, attempt.successEvent.indicator
          (canonicalPathwiseResidualEnergy attempt) omega ∂P) ≤
        ∫ omega, canonicalPathwiseResidualEnergy attempt omega ∂P :=
    integral_mono hrestricted hintegrable hpoint
  unfold canonicalSuccessRestrictedResidualNumerator canonicalResidualNumerator
  apply ENNReal.ofReal_le_ofReal
  exact (div_le_div_iff_of_pos_right hKreal).2 hintegral

/-- A finite stopped certificate gives a survival probability lower bound and a
nonnegative scale bounding the normalized residual energy on success. -/
structure FiniteStoppedCanonicalCertificate
    (attempt : SPIDER.StoppedScheduledAttempt h oracle P x₀ multiplier₀
      params confidence K X) (hK : 2 ≤ K) where
  /-- The finite stopped attempt survives the prescribed horizon with the
  lower bound `1 - confidence`. -/
  successProbability_lower :
    ENNReal.ofReal (1 - confidence) ≤ P (attempt.successEvent)
  /-- The nonnegative residual scale carried by the certificate. -/
  residualPerSuccessBound : ℝ≥0
  /-- The normalized success-restricted residual numerator is bounded by the
  success probability times the declared scale. -/
  canonicalSuccessRestrictedResidualNumerator_le :
    canonicalSuccessRestrictedResidualNumerator attempt ≤
      P (attempt.successEvent) * (residualPerSuccessBound : ℝ≥0∞)

/-- With the prescribed base budget and error coefficient, the stopped path and
SPIDER recursion bound the unrestricted normalized residual numerator by the
stochastic complexity constant divided by the output range. -/
theorem canonicalResidualNumerator_le_of_schedule
    (attempt : SPIDER.StoppedScheduledAttempt h oracle P x₀ multiplier₀
      params confidence K X)
    (hK : 2 ≤ K)
    (path : FiniteStoppedPath attempt)
    (recursion : FiniteStoppedSPIDERRecursion attempt)
    (hbudget : path.baseStepBudget =
      LALM.Base.initialStepBound h params)
    (hcoefficient : path.errorStepCoefficient =
      LALM.Base.errorStepConstant h params) :
    canonicalResidualNumerator attempt ≤
      ENNReal.ofReal
        (LALM.StochasticComplexity.complexityConstant
           (LALM.stochasticResidualConstant h params.delta params.beta
             params.rho params.multiplierBound)
           oracle.noiseLevel (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params) /
          ((K : ℝ) - 1)) := by
  have hKreal : 0 < (K : ℝ) - 1 := by
    have hKnat : 1 < K := by omega
    exact sub_pos.mpr (by exact_mod_cast hKnat)
  have hreal := finiteStoppedCanonicalResidualNumerator_le
    (f' := f) (c' := c) attempt hK path recursion hbudget hcoefficient
  unfold canonicalResidualNumerator
  apply ENNReal.ofReal_le_ofReal
  exact (div_le_div_iff_of_pos_right hKreal).2 hreal

/-- With the prescribed base budget and error coefficient, the stopped path and
SPIDER recursion bound the success-restricted normalized residual numerator by
the stochastic complexity constant divided by the output range. -/
theorem successRestrictedNumerator_le_of_schedule
    (attempt : SPIDER.StoppedScheduledAttempt h oracle P x₀ multiplier₀
      params confidence K X)
    (hK : 2 ≤ K)
    (path : FiniteStoppedPath attempt)
    (recursion : FiniteStoppedSPIDERRecursion attempt)
    (hbudget : path.baseStepBudget =
      LALM.Base.initialStepBound h params)
    (hcoefficient : path.errorStepCoefficient =
      LALM.Base.errorStepConstant h params) :
    canonicalSuccessRestrictedResidualNumerator attempt ≤
      ENNReal.ofReal
        (LALM.StochasticComplexity.complexityConstant
           (LALM.stochasticResidualConstant h params.delta params.beta
             params.rho params.multiplierBound)
           oracle.noiseLevel (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params) /
          ((K : ℝ) - 1)) := by
  have hintegrable := integrable_canonicalPathwiseResidualEnergy_of_prefixInvariant
    (f' := f) (c' := c) attempt path.invariant hK
  exact (canonicalSuccessRestrictedResidualNumerator_le attempt hK hintegrable).trans
    (canonicalResidualNumerator_le_of_schedule
      (f := f) (c := c) attempt hK path recursion hbudget hcoefficient)

/-- Construct a stopped certificate from a survival probability lower bound
and a bound on the normalized success-restricted residual numerator. The
residual scale divides the supplied bound by `(1 - confidence) * (K - 1)`
and takes its nonnegative part. -/
@[expose] noncomputable def FiniteStoppedCanonicalCertificate.ofNumerator
    (attempt : SPIDER.StoppedScheduledAttempt h oracle P x₀ multiplier₀
      params confidence K X)
    (hK : 2 ≤ K)
    (confidence_lt_one : confidence < 1)
    (hprobability : ENNReal.ofReal (1 - confidence) ≤
      P (attempt.successEvent))
    (bound : ℝ)
    (hnumerator : canonicalSuccessRestrictedResidualNumerator attempt ≤
      ENNReal.ofReal (bound / ((K : ℝ) - 1))) :
    FiniteStoppedCanonicalCertificate attempt hK := by
  let residualBound : ℝ≥0 := Real.toNNReal
    (bound / ((1 - confidence) * ((K : ℝ) - 1)))
  have hKreal : 0 < (K : ℝ) - 1 := by
    have hKnat : 1 < K := by omega
    exact sub_pos.mpr (by exact_mod_cast hKnat)
  have honeMinus : 0 < 1 - confidence := sub_pos.mpr confidence_lt_one
  have hscale : (residualBound : ℝ≥0∞) =
      ENNReal.ofReal
        (bound / ((1 - confidence) * ((K : ℝ) - 1))) := by
    rfl
  have hnormalize :
      ENNReal.ofReal (bound / ((K : ℝ) - 1)) =
        ENNReal.ofReal (1 - confidence) * (residualBound : ℝ≥0∞) := by
    rw [hscale, ← ENNReal.ofReal_mul honeMinus.le]
    congr 1
    field_simp [honeMinus.ne', hKreal.ne']
  have hresidual : canonicalSuccessRestrictedResidualNumerator attempt ≤
      P (attempt.successEvent) * (residualBound : ℝ≥0∞) := by
    calc
      canonicalSuccessRestrictedResidualNumerator attempt ≤
          ENNReal.ofReal (bound / ((K : ℝ) - 1)) := hnumerator
      _ = ENNReal.ofReal (1 - confidence) *
          (residualBound : ℝ≥0∞) := hnormalize
      _ ≤ P (attempt.successEvent) * (residualBound : ℝ≥0∞) := by
        simpa only [mul_comm] using
          mul_le_mul_left hprobability (residualBound : ℝ≥0∞)
  exact {
    successProbability_lower := hprobability
    residualPerSuccessBound := residualBound
    canonicalSuccessRestrictedResidualNumerator_le := hresidual }

/-- For a horizon of at least two and confidence in `(0, 1)`, a survival lower bound
and a normalized success-restricted numerator bound yield a certificate with
scale `Real.toNNReal (bound / ((1 - confidence) * (K - 1)))`. -/
theorem finiteStoppedCanonicalCertificate_exists_of_numerator
    (attempt : SPIDER.StoppedScheduledAttempt h oracle P x₀ multiplier₀
      params confidence K X)
    (hK : 2 ≤ K)
    (_confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1)
    (hprobability : ENNReal.ofReal (1 - confidence) ≤
      P (attempt.successEvent))
    (bound : ℝ)
    (hnumerator : canonicalSuccessRestrictedResidualNumerator attempt ≤
      ENNReal.ofReal (bound / ((K : ℝ) - 1))) :
    ∃ certificate : FiniteStoppedCanonicalCertificate attempt hK,
      certificate.residualPerSuccessBound =
        Real.toNNReal
          (bound / ((1 - confidence) * ((K : ℝ) - 1))) := by
  exact ⟨FiniteStoppedCanonicalCertificate.ofNumerator attempt hK
    confidence_lt_one hprobability bound hnumerator, rfl⟩

/-- A stopped path, SPIDER recursion and exit control with the prescribed budget,
coefficient and threshold give a certificate whose residual scale is the
stochastic complexity constant divided by
`(1 - confidence) * (K - 1)` before taking the nonnegative part. -/
theorem finiteStoppedCanonicalSourceCertificate_exists
    (attempt : SPIDER.StoppedScheduledAttempt h oracle P x₀ multiplier₀
      params confidence K X)
    (hK : 2 ≤ K)
    (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1)
    (path : FiniteStoppedPath attempt)
    (recursion : FiniteStoppedSPIDERRecursion attempt)
    (hbudget : path.baseStepBudget =
      LALM.Base.initialStepBound h params)
    (hcoefficient : path.errorStepCoefficient =
      LALM.Base.errorStepConstant h params)
    (control : FiniteStoppedExitControl path)
    (threshold_eq : control.threshold =
      LALM.StochasticComplexity.errorAverageConstant oracle.noiseLevel
        (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params) / confidence) :
    ∃ certificate : FiniteStoppedCanonicalCertificate attempt hK,
      certificate.residualPerSuccessBound =
        Real.toNNReal
          (LALM.StochasticComplexity.complexityConstant
             (LALM.stochasticResidualConstant h params.delta params.beta
               params.rho params.multiplierBound)
             oracle.noiseLevel (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params) /
            ((1 - confidence) * ((K : ℝ) - 1))) := by
  have hprobability := finiteStoppedScheduledSuccessProbability attempt hK
    confidence_pos path recursion hbudget hcoefficient control threshold_eq
  have hnumerator :=
    successRestrictedNumerator_le_of_schedule
      (f := f) (c := c) attempt hK path recursion hbudget hcoefficient
  exact finiteStoppedCanonicalCertificate_exists_of_numerator attempt hK
    confidence_pos confidence_lt_one hprobability
    (LALM.StochasticComplexity.complexityConstant
       (LALM.stochasticResidualConstant h params.delta params.beta
         params.rho params.multiplierBound)
       oracle.noiseLevel (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params)) hnumerator

/-- For a horizon of at least two and confidence in `(0, 1)`, a canonical finite
stopped scheduled attempt has a certificate with residual scale given by the
nonnegative part of the stochastic complexity constant divided by
`(1 - confidence) * (K - 1)`. -/
theorem finiteStoppedCanonicalSourceCertificate_exists_of_canonicalAttempt
    (attempt : SPIDER.StoppedScheduledAttempt h oracle P x₀ multiplier₀
      params confidence K X)
    (hK : 2 ≤ K)
    (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1) :
    ∃ certificate : FiniteStoppedCanonicalCertificate attempt hK,
      certificate.residualPerSuccessBound =
        Real.toNNReal
          (LALM.StochasticComplexity.complexityConstant
             (LALM.stochasticResidualConstant h params.delta params.beta
               params.rho params.multiplierBound)
             oracle.noiseLevel (LALM.Base.initialStepBound h params) (LALM.Base.errorStepConstant h params) /
            ((1 - confidence) * ((K : ℝ) - 1))) := by
  obtain ⟨path, hbudget, hcoefficient⟩ :=
    finiteStoppedPath_exists attempt (by omega)
  have objectiveBound : FiniteStoppedObjectiveExitBound path :=
    finiteStoppedObjectiveExitBound_of_canonicalCertificate
      (canonicalFiniteStoppedPathCertificate attempt) (by omega) path
  obtain ⟨control, threshold_eq⟩ :=
    finiteStoppedExitControl_exists_of_objectiveExitBound path objectiveBound
      confidence_pos
  exact finiteStoppedCanonicalSourceCertificate_exists attempt hK
    confidence_pos confidence_lt_one path
    (canonicalFiniteStoppedSPIDERRecursion attempt) hbudget hcoefficient
    control threshold_eq

namespace FiniteStoppedCanonicalCertificate

/-- Choose the specified finite certificate for a canonical stopped scheduled
attempt with horizon at least two and confidence in `(0, 1)`. -/
@[expose] noncomputable def ofCanonicalAttempt
    (attempt : SPIDER.StoppedScheduledAttempt h oracle P x₀ multiplier₀
      params confidence K X)
    (hK : 2 ≤ K) (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1) :
    FiniteStoppedCanonicalCertificate attempt hK :=
  Classical.choose
    (finiteStoppedCanonicalSourceCertificate_exists_of_canonicalAttempt
      attempt hK confidence_pos confidence_lt_one)

/-- The chosen canonical attempt certificate has residual scale equal to the
nonnegative part of the stochastic complexity constant divided by
`(1 - confidence) * (K - 1)`. -/
theorem ofCanonicalAttempt_residualPerSuccessBound
    (attempt : SPIDER.StoppedScheduledAttempt h oracle P x₀ multiplier₀
      params confidence K X)
    (hK : 2 ≤ K) (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1) :
    FiniteStoppedCanonicalCertificate.residualPerSuccessBound
        (ofCanonicalAttempt attempt hK confidence_pos
          confidence_lt_one) =
      Real.toNNReal
        (LALM.StochasticComplexity.complexityConstant
          (LALM.stochasticResidualConstant h params.delta params.beta
            params.rho params.multiplierBound)
          oracle.noiseLevel (LALM.Base.initialStepBound h params)
          (LALM.Base.errorStepConstant h params) /
          ((1 - confidence) * ((K : ℝ) - 1))) :=
  Classical.choose_spec
    (finiteStoppedCanonicalSourceCertificate_exists_of_canonicalAttempt
      attempt hK confidence_pos confidence_lt_one)

end FiniteStoppedCanonicalCertificate

end LALM.FiniteStopped.StoppedAttemptAnalysis

end

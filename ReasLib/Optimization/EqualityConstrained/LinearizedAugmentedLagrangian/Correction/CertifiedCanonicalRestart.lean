module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedAnalysisPullback
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedRunCertificate
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.CanonicalRestart
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.CertifiedStoppedRestart
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedScheduleCertificate

/-!
# Certified canonical restarts for corrected LALM

A certificate for a stopped SPIDER attempt pulls back along each measure-preserving
noise projection of the countable restart product. Every copy inherits the same
residual bound per unit of success probability, and the construction supplies
independent attempts with uniform output selectors.

The module constructs certificates from a scheduled corrected run. It also gives
a construction from finite path and exit controls together with a bound on the
success-restricted residual numerator.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace LALM.Correction

universe u

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : Parameters h x₀ multiplier₀}

namespace CanonicalStoppedRestart

variable {confidence : ℝ} {K : ℕ} {hK : 2 ≤ K}
variable {X : Set (EuclideanSpace ℝ (Fin n))}

/-- A certificate for one canonical stopped scheduled attempt
induces a uniform certificate family on the countable canonical restart. -/
noncomputable def certificateFamily_of_base
    (base : SPIDER.Correction.StoppedScheduledAttempt h oracle
      (canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X)
  (baseCertificate : StoppedAttemptAnalysis.StoppedAttemptCertificate base hK) :
    ∀ i, StoppedAttemptAnalysis.StoppedAttemptCertificate
      (attempt (hK := hK) base i) hK :=
  fun i =>
    (attempt_eq_pullback (hK := hK) base i).symm ▸
      StoppedAttemptAnalysis.StoppedAttemptCertificate.pullback base baseCertificate
        (noise (Ξ := Ξ) i)
        (measurePreserving_noise (Ξ := Ξ) (ν := ν) (K := K) (hK := hK) i)

/-- Every certificate in the canonical family has
the same declared aggregate residual scale as the base certificate. -/
theorem certificateFamily_of_base_residualPerSuccessBound
    (base : SPIDER.Correction.StoppedScheduledAttempt h oracle
      (canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X)
    (baseCertificate : StoppedAttemptAnalysis.StoppedAttemptCertificate base hK)
    (i : ℕ) :
    (certificateFamily_of_base (hK := hK) base baseCertificate i).residualPerSuccessBound =
      baseCertificate.residualPerSuccessBound := by
  unfold certificateFamily_of_base
  calc
    ((attempt_eq_pullback (hK := hK) base i).symm ▸
      StoppedAttemptAnalysis.StoppedAttemptCertificate.pullback base baseCertificate
        (noise (Ξ := Ξ) i)
        (measurePreserving_noise (Ξ := Ξ) (ν := ν) (K := K)
          (hK := hK) i)).residualPerSuccessBound =
        (StoppedAttemptAnalysis.StoppedAttemptCertificate.pullback base baseCertificate
          (noise (Ξ := Ξ) i)
          (measurePreserving_noise (Ξ := Ξ) (ν := ν) (K := K)
            (hK := hK) i)).residualPerSuccessBound :=
      StoppedAttemptAnalysis.StoppedAttemptCertificate.residualPerSuccessBound_transport
        (attempt_eq_pullback (hK := hK) base i).symm
        (StoppedAttemptAnalysis.StoppedAttemptCertificate.pullback base baseCertificate
          (noise (Ξ := Ξ) i)
          (measurePreserving_noise (Ξ := Ξ) (ν := ν) (K := K) (hK := hK) i))
    _ = baseCertificate.residualPerSuccessBound :=
      StoppedAttemptAnalysis.StoppedAttemptCertificate.pullback_residualPerSuccessBound
        base baseCertificate (noise (Ξ := Ξ) i)
          (measurePreserving_noise (Ξ := Ξ) (ν := ν) (K := K) (hK := hK) i)

/-- Choose the certified canonical stopped restart induced by a
certified base stopped attempt. -/
@[expose] noncomputable def ofCertifiedBase
    (base : SPIDER.Correction.StoppedScheduledAttempt h oracle
      (canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X)
    (baseCertificate : StoppedAttemptAnalysis.StoppedAttemptCertificate base hK) :
    CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := canonicalStoppedRestartMeasure ν K hK) (x₀ := x₀)
      (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X) :=
  { restart :=
      { attempt := attempt (hK := hK) base
        outputIndex := outputIndex (Ξ := Ξ)
        outputIndex_hasLaw := outputIndex_hasLaw (Ξ := Ξ) (ν := ν)
        outputIndex_indep_attempt := outputIndex_indep_attempt (hK := hK) base
        independent_attempt := independent_attempt (hK := hK) base }
    certificate := certificateFamily_of_base (hK := hK) base baseCertificate }

/-- A certified base attempt gives an inhabitant of the type of certified canonical stopped restarts. -/
theorem nonempty_ofCertifiedBase
    (base : SPIDER.Correction.StoppedScheduledAttempt h oracle
      (canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X)
  (baseCertificate : StoppedAttemptAnalysis.StoppedAttemptCertificate base hK) :
    Nonempty (CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := canonicalStoppedRestartMeasure ν K hK) (x₀ := x₀)
      (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X)) :=
  ⟨ofCertifiedBase (hK := hK) base baseCertificate⟩

/-- A corrected run on the canonical product space
directly supplies a certified finite stopped restart, without an external
finite-certificate hypothesis. -/
noncomputable def ofScheduledRun
    (run : SPIDER.Correction.ScheduledRun h oracle
      (canonicalProductMeasure ν) x₀ multiplier₀ params K)
    (hK : 2 ≤ K) (confidence : ℝ)
    (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (h_sample_meas : ∀ k i, Measurable (run.sample k i)) :
    CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := canonicalStoppedRestartMeasure ν K hK) (x₀ := x₀)
      (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X) :=
  ofCertifiedBase (hK := hK)
    (StoppedAttempt.ofScheduledRun run confidence X hX
      initial_mem h_region h_sample_meas)
    (StoppedAttempt.certificateOfScheduledRun run hK
      confidence confidence_pos confidence_lt_one X hX initial_mem h_region
      h_sample_meas)

/-- The `i`th attempt of the explicitly certified
canonical restart is the measure-preserving pullback of the base attempt at
restart coordinate `i`. -/
@[simp] theorem ofCertifiedBase_attempt
    (base : SPIDER.Correction.StoppedScheduledAttempt h oracle
      (canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X)
    (baseCertificate : StoppedAttemptAnalysis.StoppedAttemptCertificate base hK)
    (i : ℕ) :
    (ofCertifiedBase (hK := hK) base
        baseCertificate).restart.attempt i =
      attempt (hK := hK) base i := by
  rfl

/-- The `i`th certificate of the explicitly
certified canonical restart is the transported base certificate. -/
@[simp] theorem ofCertifiedBase_certificate
    (base : SPIDER.Correction.StoppedScheduledAttempt h oracle
      (canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X)
    (baseCertificate : StoppedAttemptAnalysis.StoppedAttemptCertificate base hK)
    (i : ℕ) :
    (ofCertifiedBase (hK := hK) base
        baseCertificate).certificate i =
      certificateFamily_of_base (hK := hK) base baseCertificate i := by
  rfl

/-- Every attempt certificate in the explicit
canonical restart retains the base certificate's aggregate residual scale. -/
@[simp] theorem ofCertifiedBase_residualPerSuccessBound
    (base : SPIDER.Correction.StoppedScheduledAttempt h oracle
      (canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X)
    (baseCertificate : StoppedAttemptAnalysis.StoppedAttemptCertificate base hK)
    (i : ℕ) :
    ((ofCertifiedBase (hK := hK) base
        baseCertificate).certificate i).residualPerSuccessBound =
      baseCertificate.residualPerSuccessBound := by
  rw [ofCertifiedBase_certificate,
    certificateFamily_of_base_residualPerSuccessBound]

/-- Every attempt in the run-induced canonical
restart carries the normalized residual scale. -/
theorem ofScheduledRun_residualPerSuccessBound
    (run : SPIDER.Correction.ScheduledRun h oracle
      (canonicalProductMeasure ν) x₀ multiplier₀ params K)
    (hK : 2 ≤ K) (confidence : ℝ)
    (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (h_sample_meas : ∀ k i, Measurable (run.sample k i)) (i : ℕ) :
    ((ofScheduledRun run hK confidence
        confidence_pos confidence_lt_one X hX initial_mem h_region
        h_sample_meas).certificate i).residualPerSuccessBound =
      StoppedAttemptAnalysis.normalizedResidualScale
        (stochasticComplexityConstant h oracle params) confidence K := by
  rw [ofScheduledRun,
    ofCertifiedBase_residualPerSuccessBound,
    StoppedAttempt.certificateOfScheduledRun_residualPerSuccessBound]

open StoppedAttemptAnalysis

/-- A finite corrected SPIDER base attempt on the canonical product measure with
horizon at least two, confidence in `(0, 1)`, the prescribed path and exit controls,
and a success-restricted residual numerator bound yields a certified canonical stopped
restart with the bound's normalized residual scale on every copy. -/
theorem exists_of_finiteSchedule
    (base : SPIDER.Correction.StoppedScheduledAttempt h oracle
      (canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X)
    (hK : 2 ≤ K) (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1)
    (path : FiniteStoppedPath base)
    (budget_eq : path.baseStepBudget = initialStepBound h params)
    (coefficient_eq : path.errorStepCoefficient = errorStepConstant h params)
    (control : FiniteStoppedExitControl base)
    (threshold_eq : control.threshold =
      errorAverageConstant h oracle params / confidence)
    (residualNumeratorBound : ℝ)
    (residualNumerator_le : successRestrictedResidualNumerator base hK ≤
      ENNReal.ofReal (residualNumeratorBound / ((K : ℝ) - 1))) :
    ∃ certified : CertifiedStoppedSafeguardedRestart (h := h) (oracle := oracle)
        (ℙ := canonicalStoppedRestartMeasure ν K hK) (x₀ := x₀)
        (multiplier₀ := multiplier₀) (params := params)
        (confidence := confidence) (K := K) (hK := hK) (X := X),
      ∀ i, (certified.certificate i).residualPerSuccessBound =
        normalizedResidualScale residualNumeratorBound confidence K := by
  obtain ⟨certificate, certificate_scale⟩ :=
    StoppedAttemptCertificate.exists_of_schedule base hK confidence_pos
      confidence_lt_one path budget_eq coefficient_eq control threshold_eq
      residualNumeratorBound residualNumerator_le
  let certified := ofCertifiedBase (hK := hK) base certificate
  refine ⟨certified, ?_⟩
  intro i
  calc
    (certified.certificate i).residualPerSuccessBound =
        certificate.residualPerSuccessBound :=
      ofCertifiedBase_residualPerSuccessBound base certificate i
    _ = normalizedResidualScale residualNumeratorBound confidence K :=
      certificate_scale

end CanonicalStoppedRestart

end LALM.Correction

end

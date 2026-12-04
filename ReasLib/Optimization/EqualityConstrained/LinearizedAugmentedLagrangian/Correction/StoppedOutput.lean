module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedObservables
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.UniformOutput
public import ReasLib.Optimization.EqualityConstrained.KKT

/-!
# Uniform output of a finite stopped attempt

The output law is the product of a uniform selector on `1, …, K - 1`
and the law of the finite stopped-attempt record. On successful records,
the output integrand is the squared KKT residual extension at the
selected successor. It is zero on the other records.

A certificate gives a lower bound on success probability and bounds the
integral of the residual by that probability times a finite nonnegative
scale. The normalization lemma constructs this scale from separate
probability and residual bounds.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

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

open StochasticRun.Localization

variable {Q B b : ℕ+} {confidence : ℝ} {K : ℕ}
variable {X : Set (EuclideanSpace ℝ (Fin n))}

/-- The finite output-record type used by one stopped
attempt together with its independent uniform selector. -/
abbrev stoppedAttemptOutputRecordType
    (Ξ : Type u) (n m K : ℕ) :=
  ℕ × stoppedAttemptFiniteObservableType Ξ n m K

/-- The finite output records whose selector is in the
uniform support and whose stopped attempt succeeds. -/
@[expose] def successfulOutputRecord
    (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) :
    Set (stoppedAttemptOutputRecordType Ξ n m K) :=
  {z | z.1 ∈ Finset.Icc 1 (K - 1) ∧
    z.2 ∈ successRecord (Ξ := Ξ) (n := n) (m := m) K X}

omit [MeasurableSpace Ξ] in
/-- Membership in the successful output-record set
means selector support together with finite stopped success. -/
theorem mem_successfulOutputRecord_iff
    (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (z : stoppedAttemptOutputRecordType Ξ n m K) :
    z ∈ successfulOutputRecord (Ξ := Ξ) (n := n) (m := m) K X ↔
      z.1 ∈ Finset.Icc 1 (K - 1) ∧
        z.2 ∈ successRecord (Ξ := Ξ) (n := n) (m := m) K X := by
  rfl

/-- The successful finite output-record set is
measurable. -/
theorem measurableSet_successfulOutputRecord
    (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X) :
    MeasurableSet
      (successfulOutputRecord (Ξ := Ξ) (n := n) (m := m) K X) := by
  unfold successfulOutputRecord
  exact ((Finset.Icc 1 (K - 1)).measurableSet.preimage measurable_fst).inter
    ((measurableSet_successRecord (Ξ := Ξ) (n := n) (m := m) K X hX).preimage
      measurable_snd)

/-- The product law of a uniform output selector and
the finite stopped-attempt observable. -/
@[expose] noncomputable def stoppedAttemptOutputMeasure
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (hK : 2 ≤ K) :
    Measure (stoppedAttemptOutputRecordType Ξ n m K) :=
  (LALM.StochasticRun.UniformOutput.indexLaw K hK).toMeasure.prod
    (P.map (stoppedAttemptFiniteObservable attempt))

/-- The stopped output-record law is the selector law
times the mapped finite-attempt law. -/
theorem stoppedAttemptOutputMeasure_def
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (hK : 2 ≤ K) :
    stoppedAttemptOutputMeasure attempt hK =
      (LALM.StochasticRun.UniformOutput.indexLaw K hK).toMeasure.prod
        (P.map (stoppedAttemptFiniteObservable attempt)) := by
  rfl

/-- A finite uniform-output record contributes the squared regularity-region
extension of the KKT residual at the selected successor on success, and zero
otherwise. If the localization set lies in the regularity region, the extension
agrees with the raw residual on successful records. -/
@[expose] noncomputable def outputResidualIntegrand
    (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (output : stoppedAttemptOutputRecordType Ξ n m K) : ℝ≥0∞ :=
  (successfulOutputRecord (Ξ := Ξ) (n := n) (m := m) K X).indicator
    (fun output ↦ ENNReal.ofReal
      (KKT.residualExtension h
        (output.2.2.1 (Fin.ofNat (K + 1) (output.1 + 1)),
          output.2.2.2.1 (Fin.ofNat (K + 1) (output.1 + 1))) ^ 2)) output

omit [MeasurableSpace Ξ] in
/-- The output residual integrand is the indicator of successful records applied
to the squared extended KKT residual at the selected successor. -/
theorem outputResidualIntegrand_def
    (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (output : stoppedAttemptOutputRecordType Ξ n m K) :
    outputResidualIntegrand (h := h) K X output =
      (successfulOutputRecord (Ξ := Ξ) (n := n) (m := m) K X).indicator
        (fun output ↦ ENNReal.ofReal
          (KKT.residualExtension h
            (output.2.2.1 (Fin.ofNat (K + 1) (output.1 + 1)),
              output.2.2.2.1 (Fin.ofNat (K + 1) (output.1 + 1))) ^ 2)) output := by
  rfl

/-- The successful-record residual integrand is
measurable whenever the finite localization set is measurable. -/
theorem measurable_outputResidualIntegrand
    (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X) :
    Measurable (outputResidualIntegrand (Ξ := Ξ) (m := m) (h := h) K X) := by
  let pointProjection :
      stoppedAttemptFiniteObservableType Ξ n m K →
        (Fin (K + 1) → EuclideanSpace ℝ (Fin n)) :=
    fun output ↦ output.2.1
  have hpointProjection : Measurable pointProjection :=
    measurable_fst.comp measurable_snd
  let pointAt : ℕ → stoppedAttemptFiniteObservableType Ξ n m K →
      EuclideanSpace ℝ (Fin n) :=
    fun k output ↦ pointProjection output (Fin.ofNat (K + 1) (k + 1))
  have hpointAt (k : ℕ) : Measurable (pointAt k) :=
    (measurable_pi_apply (Fin.ofNat (K + 1) (k + 1))).comp hpointProjection
  have hpoint : Measurable
      (fun output : stoppedAttemptOutputRecordType Ξ n m K ↦
        output.2.2.1 (Fin.ofNat (K + 1) (output.1 + 1))) := by
    simpa only [pointAt, pointProjection] using
      measurable_from_prod_countable_right hpointAt
  let multiplierProjection :
      stoppedAttemptFiniteObservableType Ξ n m K →
        (Fin (K + 1) → EuclideanSpace ℝ (Fin m)) :=
    fun output ↦ output.2.2.1
  have hmultiplierProjection : Measurable multiplierProjection :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  let multiplierAt : ℕ → stoppedAttemptFiniteObservableType Ξ n m K →
      EuclideanSpace ℝ (Fin m) :=
    fun k output ↦ multiplierProjection output (Fin.ofNat (K + 1) (k + 1))
  have hmultiplierAt (k : ℕ) : Measurable (multiplierAt k) :=
    (measurable_pi_apply (Fin.ofNat (K + 1) (k + 1))).comp
      hmultiplierProjection
  have hmultiplier : Measurable
      (fun output : stoppedAttemptOutputRecordType Ξ n m K ↦
        output.2.2.2.1 (Fin.ofNat (K + 1) (output.1 + 1))) := by
    simpa only [multiplierAt, multiplierProjection] using
      measurable_from_prod_countable_right hmultiplierAt
  have hresidual :=
    (KKT.measurable_residualExtension h).comp (hpoint.prodMk hmultiplier)
  unfold outputResidualIntegrand
  exact (hresidual.pow_const 2).ennreal_ofReal.indicator
    (measurableSet_successfulOutputRecord K X hX)

/-- The residual numerator restricted to a stopped
attempt's finite success event. -/
@[expose] noncomputable def successRestrictedResidualNumerator
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (hK : 2 ≤ K) : ℝ≥0∞ :=
  ∫⁻ output, outputResidualIntegrand (h := h) K X output
    ∂stoppedAttemptOutputMeasure attempt hK

/-- The success-restricted residual numerator is the integral of the output
residual integrand under the selector and stopped-record product law. -/
theorem successRestrictedResidualNumerator_def
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (hK : 2 ≤ K) :
    successRestrictedResidualNumerator attempt hK =
      ∫⁻ output, outputResidualIntegrand (h := h) K X output
        ∂stoppedAttemptOutputMeasure attempt hK := by
  rfl

/-- A stopped attempt certificate records the substantive
finite-horizon success-probability and success-restricted residual estimates.
Measurability, integrability, and nonnegativity of its bounded energy
observables are derived from the stopped attempt itself. -/
structure StoppedAttemptCertificate
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (hK : 2 ≤ K) where
  /-- The finite success event has the certified probability lower bound. -/
  successProbability_lower :
    ENNReal.ofReal (1 - confidence) ≤ P (successEvent attempt)
  /-- The finite nonnegative residual scale used by the aggregate
  success-restricted estimate. -/
  residualPerSuccessBound : ℝ≥0
  /-- The finite success-restricted residual numerator is bounded by the
  success probability times the declared residual scale. -/
  successRestrictedResidual_le :
    successRestrictedResidualNumerator attempt hK ≤
      P (successEvent attempt) * (residualPerSuccessBound : ℝ≥0∞)

/-- Increasing the residual scale preserves the success-probability lower bound
and weakens the aggregate success-restricted residual upper bound. -/
def StoppedAttemptCertificate.weakenResidualBound
    {attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X}
    {hK : 2 ≤ K} (certificate : StoppedAttemptCertificate attempt hK)
    (bound : ℝ≥0) (hbound : certificate.residualPerSuccessBound ≤ bound) :
    StoppedAttemptCertificate attempt hK where
  successProbability_lower := certificate.successProbability_lower
  residualPerSuccessBound := bound
  successRestrictedResidual_le :=
    certificate.successRestrictedResidual_le.trans
      (mul_le_mul_right (ENNReal.coe_le_coe.mpr hbound) (P (successEvent attempt)))

/-- The nonnegative scale obtained by dividing a finite-horizon residual numerator bound
by the success-probability lower bound `1 - confidence` and the output horizon `K - 1`. -/
@[expose] noncomputable def normalizedResidualScale
    (bound confidence : ℝ) (K : ℕ) : ℝ≥0 :=
  Real.toNNReal (bound / ((1 - confidence) * ((K : ℝ) - 1)))

/-- Coercing the normalized finite residual scale to `ℝ≥0∞` gives `ENNReal.ofReal`
of the same quotient. -/
theorem coe_normalizedResidualScale
    (bound confidence : ℝ) (K : ℕ) :
    (normalizedResidualScale bound confidence K : ℝ≥0∞) =
      ENNReal.ofReal (bound / ((1 - confidence) * ((K : ℝ) - 1))) := by
  rfl

/-- A finite stopped attempt with horizon at least two and confidence below one
admits a certificate with the normalized residual scale whenever its success
probability is at least `1 - confidence` and its success-restricted residual
numerator is at most `bound / (K - 1)` in `ℝ≥0∞`. -/
theorem StoppedAttemptCertificate.exists_of_probability_and_residual
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (hK : 2 ≤ K) (confidence_lt_one : confidence < 1)
    (hprobability : ENNReal.ofReal (1 - confidence) ≤ P (successEvent attempt))
    (bound : ℝ)
    (hnumerator : successRestrictedResidualNumerator attempt hK ≤
      ENNReal.ofReal (bound / ((K : ℝ) - 1))) :
    ∃ certificate : StoppedAttemptCertificate attempt hK,
      certificate.residualPerSuccessBound =
        normalizedResidualScale bound confidence K := by
  let residualBound := normalizedResidualScale bound confidence K
  have hKnat : 1 < K := by omega
  have hKreal : (1 : ℝ) < (K : ℝ) := by exact_mod_cast hKnat
  have hdenominator : 0 < (K : ℝ) - 1 := sub_pos.mpr hKreal
  have honeMinus : 0 < 1 - confidence := sub_pos.mpr confidence_lt_one
  have hresidualBoundCoe : (residualBound : ℝ≥0∞) =
      ENNReal.ofReal (bound / ((1 - confidence) * ((K : ℝ) - 1))) := by
    exact coe_normalizedResidualScale bound confidence K
  have hnormalize :
      ENNReal.ofReal (bound / ((K : ℝ) - 1)) =
        ENNReal.ofReal (1 - confidence) * (residualBound : ℝ≥0∞) := by
    rw [hresidualBoundCoe]
    rw [← ENNReal.ofReal_mul honeMinus.le]
    congr 1
    field_simp [honeMinus.ne', hdenominator.ne']
  have hresidual : successRestrictedResidualNumerator attempt hK ≤
      P (successEvent attempt) * (residualBound : ℝ≥0∞) := by
    calc
      successRestrictedResidualNumerator attempt hK ≤
          ENNReal.ofReal (bound / ((K : ℝ) - 1)) := hnumerator
      _ = ENNReal.ofReal (1 - confidence) * (residualBound : ℝ≥0∞) :=
        hnormalize
      _ ≤ P (successEvent attempt) * (residualBound : ℝ≥0∞) := by
        simpa only [mul_comm] using
          mul_le_mul_left hprobability (residualBound : ℝ≥0∞)
  refine ⟨{
    successProbability_lower := hprobability
    residualPerSuccessBound := residualBound
    successRestrictedResidual_le := hresidual }, rfl⟩

/-- The success weight and restricted residual as a
function of one finite stopped output record. -/
@[expose] noncomputable def stoppedOutputRecordSummary
    (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (output : stoppedAttemptOutputRecordType Ξ n m K) : ℝ≥0∞ × ℝ≥0∞ :=
  ((successfulOutputRecord (Ξ := Ξ) (n := n) (m := m) K X).indicator
      (fun _ ↦ 1) output,
    outputResidualIntegrand (h := h) K X output)

/-- The success indicator and restricted residual form a measurable summary
when the localization set is measurable. -/
theorem measurable_stoppedOutputRecordSummary
    (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X) :
    Measurable (stoppedOutputRecordSummary
      (Ξ := Ξ) (m := m) (h := h) K X) :=
  (measurable_const.indicator
      (measurableSet_successfulOutputRecord K X hX)).prodMk
    (measurable_outputResidualIntegrand K X hX)

/-- Evaluate the finite stopped primal record at its
uniform output index. -/
@[expose] def stoppedOutputRecordPoint
    (output : stoppedAttemptOutputRecordType Ξ n m K) :
    EuclideanSpace ℝ (Fin n) :=
  output.2.2.1 (Fin.ofNat (K + 1) (output.1 + 1))

/-- Evaluate the finite stopped multiplier record at
its uniform output index. -/
@[expose] def stoppedOutputRecordMultiplier
    (output : stoppedAttemptOutputRecordType Ξ n m K) :
    EuclideanSpace ℝ (Fin m) :=
  output.2.2.2.1 (Fin.ofNat (K + 1) (output.1 + 1))

/-- The finite record primal evaluator is measurable. -/
theorem measurable_stoppedOutputRecordPoint :
    Measurable (stoppedOutputRecordPoint (Ξ := Ξ) (n := n) (m := m) (K := K)) := by
  let pointProjection :
      stoppedAttemptFiniteObservableType Ξ n m K →
        (Fin (K + 1) → EuclideanSpace ℝ (Fin n)) :=
    fun output ↦ output.2.1
  have hpointProjection : Measurable pointProjection := by
    have hrest : Measurable
        (fun output : stoppedAttemptFiniteObservableType Ξ n m K ↦ output.2) :=
      measurable_snd
    exact measurable_fst.comp hrest
  let g : ℕ → stoppedAttemptFiniteObservableType Ξ n m K →
      EuclideanSpace ℝ (Fin n) :=
    fun k output ↦ pointProjection output (Fin.ofNat (K + 1) (k + 1))
  have hg : ∀ k, Measurable (g k) := by
    intro k
    exact (measurable_pi_apply (Fin.ofNat (K + 1) (k + 1))).comp
      hpointProjection
  have hglobal : Measurable
      (fun output : ℕ × stoppedAttemptFiniteObservableType Ξ n m K ↦
        g output.1 output.2) :=
    measurable_from_prod_countable_right (fun k ↦ hg k)
  change Measurable
    (fun output : ℕ × stoppedAttemptFiniteObservableType Ξ n m K ↦
      output.2.2.1 (Fin.ofNat (K + 1) (output.1 + 1)))
  simpa only [g, pointProjection] using hglobal

/-- The finite record multiplier evaluator is
measurable. -/
theorem measurable_stoppedOutputRecordMultiplier :
    Measurable
      (stoppedOutputRecordMultiplier (Ξ := Ξ) (n := n) (m := m) (K := K)) := by
  let multiplierProjection :
      stoppedAttemptFiniteObservableType Ξ n m K →
        (Fin (K + 1) → EuclideanSpace ℝ (Fin m)) :=
    fun output ↦ output.2.2.1
  have hmultiplierProjection : Measurable multiplierProjection := by
    have hrest : Measurable
        (fun output : stoppedAttemptFiniteObservableType Ξ n m K ↦ output.2) :=
      measurable_snd
    have hmultiplierRest : Measurable
        (fun output : stoppedAttemptFiniteObservableType Ξ n m K ↦ output.2.2) :=
      measurable_snd.comp hrest
    exact measurable_fst.comp hmultiplierRest
  let g : ℕ → stoppedAttemptFiniteObservableType Ξ n m K →
      EuclideanSpace ℝ (Fin m) :=
    fun k output ↦ multiplierProjection output (Fin.ofNat (K + 1) (k + 1))
  have hg : ∀ k, Measurable (g k) := by
    intro k
    exact (measurable_pi_apply (Fin.ofNat (K + 1) (k + 1))).comp
      hmultiplierProjection
  have hglobal : Measurable
      (fun output : ℕ × stoppedAttemptFiniteObservableType Ξ n m K ↦
        g output.1 output.2) :=
    measurable_from_prod_countable_right (fun k ↦ hg k)
  change Measurable
    (fun output : ℕ × stoppedAttemptFiniteObservableType Ξ n m K ↦
      output.2.2.2.1 (Fin.ofNat (K + 1) (output.1 + 1)))
  simpa only [g, multiplierProjection] using hglobal

end StoppedAttemptAnalysis

end LALM.Correction

end

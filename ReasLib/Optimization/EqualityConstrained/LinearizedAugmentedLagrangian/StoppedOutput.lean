/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.PMF.Uniform
public import ReasLib.MeasureTheory.Integral.Prod
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedOutput
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedObservables
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedCertificate
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.UniformOutput
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.NormNum

/-!
# Uniform output from a finite stopped attempt

The squared KKT residual at the successor of an independent uniform index is
integrated over successful attempts. For a horizon `K ≥ 2`, the pathwise
residual sum gives a bound after averaging over the `K - 1` indices. A
canonical certificate bounds this integral by the success probability times
its residual bound per success.

The output record law is the product of the uniform index law and the
pushforward law of the finite stopped observable. Integrating the residual
over these records gives the same success-restricted integral.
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
open LALM.StochasticRun.UniformOutput

/-- The lower integral of the squared KKT residual at the successor of an
independent uniform output index, restricted to successful finite stopped attempts. -/
@[expose] noncomputable def canonicalUniformSuccessResidualNumerator
    (attempt : SPIDER.StoppedScheduledAttempt h oracle P x₀ multiplier₀
      params confidence K X)
    (hK : 2 ≤ K) : ℝ≥0∞ :=
  ∫⁻ output in Set.univ ×ˢ attempt.successEvent,
    ENNReal.ofReal
      (KKT.residual f c
        (canonicalPointNat attempt (output.1 + 1) output.2)
        (canonicalMultiplierNat attempt (output.1 + 1) output.2) ^ 2)
      ∂measure K hK P

/-- On a successful attempt, the canonical pathwise residual energy is the sum
of squared extended residuals at the successors of the uniform output indices. -/
theorem canonicalPathwiseResidualEnergy_eq_sum_of_success
    (attempt : SPIDER.StoppedScheduledAttempt h oracle P x₀ multiplier₀
      params confidence K X)
    (omega : Ω) (hsuccess : omega ∈ attempt.successEvent) :
    canonicalPathwiseResidualEnergy attempt omega =
      ∑ k ∈ Finset.Icc 1 (K - 1),
        KKT.residualExtension h
          (canonicalPointNat attempt (k + 1) omega,
            canonicalMultiplierNat attempt (k + 1) omega) ^ 2 := by
  have hprefix : canonicalPrefixLength attempt omega = K := by
    unfold canonicalPrefixLength
    rw [(LALM.FiniteStopped.StoppedAttempt.mem_successEvent_iff_firstExitEndpoint_eq_succ
      attempt omega).mp hsuccess]
    omega
  have hinterval : Finset.Ico 1 K = Finset.Icc 1 (K - 1) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  unfold canonicalPathwiseResidualEnergy
  rw [hinterval]
  apply Finset.sum_congr rfl
  intro k hk
  have hklt : k < K := by
    have hbounds := Finset.mem_Icc.mp hk
    omega
  rw [dite_eq_left]
  rwa [hprefix]

/-- When the horizon is at least two, the success-restricted numerator is the
converted set integral of the pathwise residual energy divided by the uniform
output support cardinality. -/
theorem canonicalSuccessRestrictedResidualNumerator_eq_setAverage
    (attempt : SPIDER.StoppedScheduledAttempt h oracle P x₀ multiplier₀
      params confidence K X)
    (hK : 2 ≤ K) :
    canonicalSuccessRestrictedResidualNumerator attempt =
      ENNReal.ofReal
          (∫ omega in attempt.successEvent,
            canonicalPathwiseResidualEnergy attempt omega ∂P) /
        (Finset.Icc 1 (K - 1)).card := by
  have hcard : (Finset.Icc 1 (K - 1)).card = K - 1 := by
    simp only [Nat.card_Icc]
    omega
  have hKreal : 0 < (K : ℝ) - 1 := by
    have hKnat : 1 < K := by omega
    exact sub_pos.mpr (by exact_mod_cast hKnat)
  unfold canonicalSuccessRestrictedResidualNumerator
  rw [integral_indicator
    (LALM.FiniteStopped.StoppedAttempt.measurableSet_successEvent attempt),
    ENNReal.ofReal_div_of_pos hKreal, hcard, ENNReal.natCast_sub,
    Nat.cast_one, ENNReal.ofReal_sub (K : ℝ) (by norm_num),
    ENNReal.ofReal_natCast, ENNReal.ofReal_one]

/-- Under the finite stopped prefix invariant, the lower integral of the squared
uniformly selected KKT residual on successful attempts is bounded by the
success-restricted canonical path numerator. -/
theorem canonicalUniformSuccessResidualNumerator_le
    (attempt : SPIDER.StoppedScheduledAttempt h oracle P x₀ multiplier₀
      params confidence K X)
    (hK : 2 ≤ K)
    (invariant : FiniteStoppedPrefixInvariant attempt) :
    canonicalUniformSuccessResidualNumerator attempt hK ≤
      canonicalSuccessRestrictedResidualNumerator attempt := by
  let s := Finset.Icc 1 (K - 1)
  let residualExtensionSquare : ℕ → Ω → ℝ := fun k omega ↦
    KKT.residualExtension h
      (canonicalPointNat attempt (k + 1) omega,
        canonicalMultiplierNat attempt (k + 1) omega) ^ 2
  have hsuccessMeasurable : MeasurableSet attempt.successEvent :=
    LALM.FiniteStopped.StoppedAttempt.measurableSet_successEvent attempt
  have hsection (k : ℕ) (hk : k ∈ s) :
      (∫⁻ omega in attempt.successEvent,
          ENNReal.ofReal
            (KKT.residual f c
              (canonicalPointNat attempt (k + 1) omega)
              (canonicalMultiplierNat attempt (k + 1) omega) ^ 2) ∂P) =
        ∫⁻ omega in attempt.successEvent,
          ENNReal.ofReal (residualExtensionSquare k omega) ∂P := by
    have hk' : k ∈ Finset.Icc 1 (K - 1) := by
      simpa only [s] using hk
    have hbounds := Finset.mem_Icc.mp hk'
    have hkEndpoint : k + 1 ≤ K := by
      omega
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem₀ hsuccessMeasurable.nullMeasurableSet] with
      omega hsuccess
    have hpointX : canonicalPointNat attempt (k + 1) omega ∈ X := by
      rw [canonicalPointNat_eq_point attempt (k + 1) hkEndpoint omega]
      let kFin : Fin K := ⟨k, by omega⟩
      have hmembership :=
        (LALM.FiniteStopped.StoppedAttempt.mem_successEvent_iff_points_mem
          attempt omega).mp hsuccess kFin
      have hindex :
          (⟨k + 1, Nat.lt_succ_iff.mpr hkEndpoint⟩ : Fin (K + 1)) =
            kFin.succ := by
        apply Fin.ext
        rfl
      rw [hindex]
      exact hmembership
    have hpointRegion : canonicalPointNat attempt (k + 1) omega ∈ h.region :=
      attempt.region_condition.thickening_subset
        (Metric.self_subset_cthickening X hpointX)
    have hextension := KKT.residualExtension_eq h
      (z := (canonicalPointNat attempt (k + 1) omega,
        canonicalMultiplierNat attempt (k + 1) omega)) hpointRegion
    dsimp only [residualExtensionSquare]
    rw [hextension]
  have hextensionMeasurable (k : ℕ) :
      Measurable (fun omega ↦
        ENNReal.ofReal (residualExtensionSquare k omega)) := by
    exact (measurable_canonicalResidualSquare attempt (k + 1)).ennreal_ofReal
  have hsumExtension :
      (∑ k ∈ s, ∫⁻ omega in attempt.successEvent,
          ENNReal.ofReal (residualExtensionSquare k omega) ∂P) =
        ENNReal.ofReal
          (∫ omega in attempt.successEvent,
            canonicalPathwiseResidualEnergy attempt omega ∂P) := by
    have hintegrable :=
      integrable_canonicalPathwiseResidualEnergy_of_prefixInvariant
        (f' := f) (c' := c) attempt invariant hK
    calc
      (∑ k ∈ s, ∫⁻ omega in attempt.successEvent,
          ENNReal.ofReal (residualExtensionSquare k omega) ∂P) =
          ∫⁻ omega in attempt.successEvent,
            ∑ k ∈ s, ENNReal.ofReal (residualExtensionSquare k omega) ∂P := by
        exact (lintegral_finsetSum s fun k _hk ↦
          hextensionMeasurable k).symm
      _ = ∫⁻ omega in attempt.successEvent,
          ENNReal.ofReal (canonicalPathwiseResidualEnergy attempt omega) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem₀ hsuccessMeasurable.nullMeasurableSet] with
          omega hsuccess
        rw [canonicalPathwiseResidualEnergy_eq_sum_of_success attempt omega hsuccess]
        exact (ENNReal.ofReal_sum_of_nonneg
          (fun k _hk ↦ sq_nonneg
            (KKT.residualExtension h
              (canonicalPointNat attempt (k + 1) omega,
                canonicalMultiplierNat attempt (k + 1) omega)))).symm
      _ = ENNReal.ofReal
          (∫ omega in attempt.successEvent,
            canonicalPathwiseResidualEnergy attempt omega ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hintegrable.integrableOn
          (ae_of_all _ fun omega ↦
            canonicalPathwiseResidualEnergy_nonneg attempt omega)).symm
  have hsumRaw :
      (∑ k ∈ s, ∫⁻ omega in attempt.successEvent,
          ENNReal.ofReal
            (KKT.residual f c
              (canonicalPointNat attempt (k + 1) omega)
              (canonicalMultiplierNat attempt (k + 1) omega) ^ 2) ∂P) =
        ENNReal.ofReal
          (∫ omega in attempt.successEvent,
            canonicalPathwiseResidualEnergy attempt omega ∂P) := by
    calc
      (∑ k ∈ s, ∫⁻ omega in attempt.successEvent,
          ENNReal.ofReal
            (KKT.residual f c
              (canonicalPointNat attempt (k + 1) omega)
              (canonicalMultiplierNat attempt (k + 1) omega) ^ 2) ∂P) =
          ∑ k ∈ s, ∫⁻ omega in attempt.successEvent,
            ENNReal.ofReal (residualExtensionSquare k omega) ∂P := by
        apply Finset.sum_congr rfl
        intro k hk
        exact hsection k hk
      _ = ENNReal.ofReal
          (∫ omega in attempt.successEvent,
            canonicalPathwiseResidualEnergy attempt omega ∂P) := hsumExtension
  have huniform := setLIntegral_le_uniformAverage (ℙ := P) K hK
    attempt.successEvent
    (fun output ↦ ENNReal.ofReal
      (KKT.residual f c
        (canonicalPointNat attempt (output.1 + 1) output.2)
        (canonicalMultiplierNat attempt (output.1 + 1) output.2) ^ 2))
  unfold canonicalUniformSuccessResidualNumerator
  calc
    (∫⁻ output in Set.univ ×ˢ attempt.successEvent,
        ENNReal.ofReal
          (KKT.residual f c
            (canonicalPointNat attempt (output.1 + 1) output.2)
            (canonicalMultiplierNat attempt (output.1 + 1) output.2) ^ 2)
          ∂measure K hK P) ≤
        (∑ k ∈ s, ∫⁻ omega in attempt.successEvent,
          ENNReal.ofReal
            (KKT.residual f c
              (canonicalPointNat attempt (k + 1) omega)
              (canonicalMultiplierNat attempt (k + 1) omega) ^ 2) ∂P) /
          s.card := by
      simpa only [s] using huniform
    _ = ENNReal.ofReal
          (∫ omega in attempt.successEvent,
            canonicalPathwiseResidualEnergy attempt omega ∂P) /
        (Finset.Icc 1 (K - 1)).card := by
      rw [hsumRaw]
    _ = canonicalSuccessRestrictedResidualNumerator attempt :=
      (canonicalSuccessRestrictedResidualNumerator_eq_setAverage attempt hK).symm

/-- Under the finite stopped prefix invariant, a canonical certificate bounds the
success-restricted squared residual integral for the independent uniform selector
by the success probability times the certificate’s per-success residual bound. -/
theorem FiniteStoppedCanonicalCertificate.uniformSuccessResidualNumerator_le
    {attempt : SPIDER.StoppedScheduledAttempt h oracle P x₀ multiplier₀
      params confidence K X}
    {hK : 2 ≤ K}
    (certificate : FiniteStoppedCanonicalCertificate attempt hK)
    (invariant : FiniteStoppedPrefixInvariant attempt) :
    canonicalUniformSuccessResidualNumerator attempt hK ≤
      P attempt.successEvent *
        (certificate.residualPerSuccessBound : ℝ≥0∞) := by
  exact (canonicalUniformSuccessResidualNumerator_le attempt hK invariant).trans
    certificate.canonicalSuccessRestrictedResidualNumerator_le

open LALM.Correction.StoppedAttemptAnalysis
  (stoppedAttemptOutputRecordType successfulOutputRecord
   outputResidualIntegrand measurable_outputResidualIntegrand)

variable {Q B b : ℕ+}

/-- The reference law of one finite output record is
the uniform selector law times the pushed-forward stopped-attempt law. -/
@[expose] noncomputable def stoppedAttemptOutputMeasure
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (hK : 2 ≤ K) : Measure (stoppedAttemptOutputRecordType Ξ n m K) :=
  (LALM.StochasticRun.UniformOutput.indexLaw K hK).toMeasure.prod
    (P.map (stoppedAttemptFiniteObservable attempt))

/-- A supported finite record coordinate agrees
with the canonical natural-index primal adapter. -/
theorem finiteObservable_point_eq_canonicalPointNat
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (hk : k ≤ K) (omega : Ω) :
    (stoppedAttemptFiniteObservable attempt omega).2.1
        (Fin.ofNat (K + 1) k) =
      canonicalPointNat attempt k omega := by
  have hfin : (Fin.ofNat (K + 1) k) =
      (⟨k, Nat.lt_succ_iff.mpr hk⟩ : Fin (K + 1)) := by
    apply Fin.ext
    simp only [Fin.ofNat_eq_cast, Fin.val_natCast]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_iff.mpr hk)
  rw [stoppedAttemptFiniteObservable_point, hfin]
  exact (canonicalPointNat_eq_point attempt k hk omega).symm

/-- A supported finite record coordinate agrees
with the canonical natural-index multiplier adapter. -/
theorem finiteObservable_multiplier_eq_canonicalMultiplierNat
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (hk : k ≤ K) (omega : Ω) :
    (stoppedAttemptFiniteObservable attempt omega).2.2.1
        (Fin.ofNat (K + 1) k) =
      canonicalMultiplierNat attempt k omega := by
  have hfin : (Fin.ofNat (K + 1) k) =
      (⟨k, Nat.lt_succ_iff.mpr hk⟩ : Fin (K + 1)) := by
    apply Fin.ext
    simp only [Fin.ofNat_eq_cast, Fin.val_natCast]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_iff.mpr hk)
  rw [stoppedAttemptFiniteObservable_multiplier, hfin]
  exact (canonicalMultiplierNat_eq_multiplier attempt k hk omega).symm

/-- After pushing the stopped-attempt coordinate
back to the original probability space, the record integrand is the canonical
success-restricted uniform-output residual. -/
theorem outputResidualIntegrand_ae_eq
    (attempt : SPIDER.StoppedScheduledAttempt h oracle P x₀ multiplier₀
      params confidence K X)
    (hK : 2 ≤ K) :
    (fun output : ℕ × Ω ↦ outputResidualIntegrand
      (h := h) K X
      (output.1, stoppedAttemptFiniteObservable attempt output.2)) =ᵐ[
        LALM.StochasticRun.UniformOutput.measure K hK P]
      fun output ↦
        (Set.univ ×ˢ attempt.successEvent).indicator
          (fun output ↦ ENNReal.ofReal
            (KKT.residual f c
              (canonicalPointNat attempt (output.1 + 1) output.2)
              (canonicalMultiplierNat attempt (output.1 + 1) output.2) ^ 2))
          output := by
  let p := LALM.StochasticRun.UniformOutput.indexLaw K hK
  have hpSupport : ∀ᵐ k ∂p.toMeasure, k ∈ Finset.Icc 1 (K - 1) := by
    rw [ae_iff_of_countable]
    intro k hkMeasure
    by_contra hk
    have hpZero : p k = 0 := by
      simp only [p, indexLaw_def,
        PMF.uniformOnFinset_apply, ite_eq_right hk]
    have hsingleton : p.toMeasure {k} = p k :=
      PMF.toMeasure_apply_singleton p k (MeasurableSet.singleton k)
    exact hkMeasure (hsingleton.trans hpZero)
  have hpSupportLifted : ∀ᵐ output ∂p.toMeasure.prod P,
      output.1 ∈ Finset.Icc 1 (K - 1) :=
    (Measure.quasiMeasurePreserving_fst (μ := p.toMeasure) (ν := P)).ae
      hpSupport
  change _ =ᵐ[p.toMeasure.prod P] _
  filter_upwards [hpSupportLifted] with output hindex
  let i := output.1
  let omega := output.2
  let record : stoppedAttemptOutputRecordType Ξ n m K :=
    (i, stoppedAttemptFiniteObservable attempt omega)
  change outputResidualIntegrand (h := h) K X record = _
  have hiBounds : i ∈ Finset.Icc 1 (K - 1) := hindex
  have hi := Finset.mem_Icc.mp hiBounds
  have hiSuccLe : i + 1 ≤ K := by omega
  have hsuccessRecord :
      record ∈ successfulOutputRecord
          (Ξ := Ξ) (n := n) (m := m) K X ↔
        omega ∈ attempt.successEvent := by
    change (i ∈ Finset.Icc 1 (K - 1) ∧
      stoppedAttemptFiniteObservable attempt omega ∈
        LALM.Correction.successRecord (Ξ := Ξ) (n := n) (m := m) K X) ↔ _
    rw [stoppedAttemptFiniteObservable_mem_successRecord_iff]
    exact and_iff_right hiBounds
  by_cases hsuccess : omega ∈ attempt.successEvent
  · have hrecord : record ∈ successfulOutputRecord
        (Ξ := Ξ) (n := n) (m := m) K X :=
      hsuccessRecord.mpr hsuccess
    have hpointX : canonicalPointNat attempt (i + 1) omega ∈ X := by
      rw [canonicalPointNat_eq_point attempt (i + 1) hiSuccLe omega]
      let k : Fin K := ⟨i, by omega⟩
      have hmem := (attempt.mem_successEvent_iff_points_mem omega).mp hsuccess k
      have hendpoint :
          (⟨i + 1, Nat.lt_succ_iff.mpr hiSuccLe⟩ : Fin (K + 1)) =
            k.succ := by
        apply Fin.ext
        rfl
      rwa [hendpoint]
    have hpointRegion :
        canonicalPointNat attempt (i + 1) omega ∈ h.region :=
      attempt.region_condition.thickening_subset
        (Metric.self_subset_cthickening X hpointX)
    have hextension := KKT.residualExtension_eq h
      (z := (canonicalPointNat attempt (i + 1) omega,
        canonicalMultiplierNat attempt (i + 1) omega)) hpointRegion
    have hproduct : output ∈ Set.univ ×ˢ attempt.successEvent :=
      ⟨Set.mem_univ _, hsuccess⟩
    unfold outputResidualIntegrand
    rw [Set.indicator_of_mem hrecord, Set.indicator_of_mem hproduct]
    change ENNReal.ofReal
        (KKT.residualExtension h
          ((stoppedAttemptFiniteObservable attempt omega).2.1
              (Fin.ofNat (K + 1) (i + 1)),
            (stoppedAttemptFiniteObservable attempt omega).2.2.1
              (Fin.ofNat (K + 1) (i + 1))) ^ 2) = _
    rw [finiteObservable_point_eq_canonicalPointNat attempt (i + 1) hiSuccLe omega,
      finiteObservable_multiplier_eq_canonicalMultiplierNat attempt (i + 1) hiSuccLe omega,
      hextension]
  · have hrecord : record ∉ successfulOutputRecord
        (Ξ := Ξ) (n := n) (m := m) K X :=
      fun hrecord ↦ hsuccess (hsuccessRecord.mp hrecord)
    have hproduct : output ∉ Set.univ ×ˢ attempt.successEvent :=
      fun houtput ↦ hsuccess houtput.2
    unfold outputResidualIntegrand
    rw [Set.indicator_of_notMem hrecord, Set.indicator_of_notMem hproduct]

/-- The finite record-law residual integral is exactly the
canonical independent-uniform success-restricted numerator. -/
theorem stoppedOutputRecordIntegral_eq_canonicalNumerator
    (attempt : SPIDER.StoppedScheduledAttempt h oracle P x₀ multiplier₀
      params confidence K X)
    (hK : 2 ≤ K) :
    (∫⁻ record, outputResidualIntegrand (h := h) K X record
        ∂stoppedAttemptOutputMeasure attempt hK) =
      canonicalUniformSuccessResidualNumerator attempt hK := by
  let observable := stoppedAttemptFiniteObservable attempt
  let muIndex :=
    (LALM.StochasticRun.UniformOutput.indexLaw K hK).toMeasure
  have hobservable : Measurable observable :=
    measurable_stoppedAttemptFiniteObservable attempt
  have hX : MeasurableSet X := attempt.measurableSet_localization
  have hintegrand : Measurable
      (outputResidualIntegrand (Ξ := Ξ) (m := m) (h := h) K X) :=
    measurable_outputResidualIntegrand
      (Ξ := Ξ) (m := m) (h := h) K X hX
  have hsuccess : NullMeasurableSet
      (Set.univ ×ˢ attempt.successEvent) (muIndex.prod P) :=
    MeasurableSet.univ.nullMeasurableSet.prod
      attempt.measurableSet_successEvent.nullMeasurableSet
  calc
    (∫⁻ record, outputResidualIntegrand (h := h) K X record
        ∂stoppedAttemptOutputMeasure attempt hK) =
        ∫⁻ output, outputResidualIntegrand (h := h) K X
          (output.1, observable output.2) ∂muIndex.prod P := by
      exact lintegral_prod_map_right (ν := P) muIndex observable hobservable
        (outputResidualIntegrand (h := h) K X) hintegrand
    _ = ∫⁻ output,
        (Set.univ ×ˢ attempt.successEvent).indicator
          (fun output ↦ ENNReal.ofReal
            (KKT.residual f c
              (canonicalPointNat attempt (output.1 + 1) output.2)
              (canonicalMultiplierNat attempt (output.1 + 1) output.2) ^ 2))
          output ∂muIndex.prod P := by
      exact lintegral_congr_ae
        (outputResidualIntegrand_ae_eq attempt hK)
    _ = ∫⁻ output in Set.univ ×ˢ attempt.successEvent,
        ENNReal.ofReal
          (KKT.residual f c
            (canonicalPointNat attempt (output.1 + 1) output.2)
            (canonicalMultiplierNat attempt (output.1 + 1) output.2) ^ 2)
          ∂muIndex.prod P := by
      exact lintegral_indicator₀ hsuccess _
    _ = canonicalUniformSuccessResidualNumerator attempt hK := by
      rfl

end LALM.FiniteStopped.StoppedAttemptAnalysis

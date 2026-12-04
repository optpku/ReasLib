module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedRun
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedUniformOutput

/-!
# Stopped certificates from scheduled correction runs

A scheduled stochastic correction run with horizon at least two induces a finite
attempt stopped at the first exit from the localization set. The estimator-error
and base-step energy bounds give the allowances for the stopped attempt. Under the
localization and sample measurability hypotheses, a confidence parameter in
`(0, 1)` yields a certificate with the normalized stochastic residual bound per
unit of success probability.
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

namespace StoppedAttempt

variable {K : ℕ}

/-- The finite stopped attempt induced by a scheduled
run has the estimator-error and base-step energy allowances. -/
theorem ofScheduledRun_energyBounds
    (run : SPIDER.Correction.ScheduledRun h oracle P x₀ multiplier₀ params K)
    (hK : 2 ≤ K) (confidence : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (h_sample_meas : ∀ k i, Measurable (run.sample k i)) :
    StoppedAttemptAnalysis.stoppedGradientErrorEnergy
        (ofScheduledRun run confidence X hX initial_mem h_region
          h_sample_meas) ≤ errorAverageConstant h oracle params ∧
      StoppedAttemptAnalysis.stoppedBaseStepEnergy
        (ofScheduledRun run confidence X hX initial_mem h_region
          h_sample_meas) ≤ stepAverageConstant h oracle params := by
  have hequalities := ofScheduledRun_stoppedEnergies_eq run confidence X
    hX initial_mem h_region h_sample_meas
  have hbounds := StochasticRun.Localization.scheduledStoppedEnergyBounds
    K hK confidence X hX
    initial_mem run h_region
  rw [hequalities.1, hequalities.2]
  exact hbounds

/-- A corrected scheduled run with horizon at least two, confidence in `(0, 1)`, and
the stated localization and sample measurability hypotheses gives a certificate for
its finite stopped attempt with the normalized stochastic complexity bound. -/
theorem exists_certificateOfScheduledRun
    (run : SPIDER.Correction.ScheduledRun h oracle P x₀ multiplier₀ params K)
    (hK : 2 ≤ K) (confidence : ℝ)
    (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (h_sample_meas : ∀ k i, Measurable (run.sample k i)) :
    ∃ certificate : StoppedAttemptAnalysis.StoppedAttemptCertificate
        (ofScheduledRun run confidence X hX initial_mem h_region
          h_sample_meas) hK,
      certificate.residualPerSuccessBound =
        StoppedAttemptAnalysis.normalizedResidualScale
        (stochasticComplexityConstant h oracle params) confidence K := by
  let attempt := ofScheduledRun run confidence X hX initial_mem h_region
    h_sample_meas
  have hsuccess : StoppedAttemptAnalysis.successEvent attempt =
      StochasticRun.Localization.survivalEvent run X K := by
    exact ofScheduledRun_successEvent_eq_survivalEvent run confidence X
      hX initial_mem h_region h_sample_meas
  have hsuccessLower : ENNReal.ofReal (1 - confidence) ≤
      P (StoppedAttemptAnalysis.successEvent attempt) := by
    rw [hsuccess]
    exact StochasticRun.Localization.survivalProbability_ge K hK confidence
      confidence_pos X hX initial_mem run h_region
  have hXregion : X ⊆ h.region := by
    intro x hx
    exact h_region.thickening_subset (Metric.self_subset_cthickening X hx)
  have hpoint : ∀ k ≤ K, ∀ omega,
      omega ∈ StochasticRun.Localization.survivalEvent run X K →
        StoppedAttempt.point attempt k omega = run.point k omega := by
    intro k hk omega hterminal
    exact ofScheduledRun_point_eq_run_of_terminalSurvival run confidence
      X hX initial_mem h_region h_sample_meas k hk omega hterminal
  have hmultiplier : ∀ k ≤ K, ∀ omega,
      omega ∈ StochasticRun.Localization.survivalEvent run X K →
        StoppedAttempt.multiplier attempt k omega = run.multiplier k omega := by
    intro k hk omega hterminal
    exact ofScheduledRun_multiplier_eq_run_of_terminalSurvival run
      confidence X hX initial_mem h_region h_sample_meas k hk omega hterminal
  have htransport :
      StoppedAttemptAnalysis.successRestrictedResidualNumerator attempt hK =
        ∫⁻ output in Set.univ ×ˢ
            StochasticRun.Localization.survivalEvent run X K,
          ENNReal.ofReal
            (KKT.residual f c
              (StochasticRun.UniformOutput.point run output)
              (StochasticRun.UniformOutput.multiplier run output) ^ 2)
          ∂LALM.StochasticRun.UniformOutput.measure K hK P := by
    exact LALM.Correction.StochasticRun.UniformOutput.successRestrictedResidualNumerator_eq_survivalIntegral
      attempt run hsuccess hpoint hmultiplier hX hXregion
  have hnumerator :
      (∫⁻ output in Set.univ ×ˢ
          StochasticRun.Localization.survivalEvent run X K,
        ENNReal.ofReal
          (KKT.residual f c
            (StochasticRun.UniformOutput.point run output)
            (StochasticRun.UniformOutput.multiplier run output) ^ 2)
        ∂LALM.StochasticRun.UniformOutput.measure K hK P) ≤
      ENNReal.ofReal
        (stochasticComplexityConstant h oracle params / ((K : ℝ) - 1)) := by
    exact StochasticRun.UniformOutput.survivalRestrictedResidualLIntegral_le
      K hK confidence X hX initial_mem run h_region
  exact StoppedAttemptAnalysis.StoppedAttemptCertificate.exists_of_probability_and_residual
    attempt hK confidence_lt_one hsuccessLower
    (stochasticComplexityConstant h oracle params) (htransport.le.trans hnumerator)

/-- Choose the finite stopped certificate induced by a
corrected scheduled run. -/
noncomputable def certificateOfScheduledRun
    (run : SPIDER.Correction.ScheduledRun h oracle P x₀ multiplier₀ params K)
    (hK : 2 ≤ K) (confidence : ℝ)
    (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (h_sample_meas : ∀ k i, Measurable (run.sample k i)) :
    StoppedAttemptAnalysis.StoppedAttemptCertificate
      (ofScheduledRun run confidence X hX initial_mem h_region
        h_sample_meas) hK :=
  Classical.choose
    (exists_certificateOfScheduledRun run hK confidence confidence_pos
      confidence_lt_one X hX initial_mem h_region h_sample_meas)

/-- The chosen stopped certificate carries the
normalized residual scale. -/
theorem certificateOfScheduledRun_residualPerSuccessBound
    (run : SPIDER.Correction.ScheduledRun h oracle P x₀ multiplier₀ params K)
    (hK : 2 ≤ K) (confidence : ℝ)
    (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (h_sample_meas : ∀ k i, Measurable (run.sample k i)) :
    (certificateOfScheduledRun run hK confidence confidence_pos
      confidence_lt_one X hX initial_mem h_region h_sample_meas).residualPerSuccessBound =
      StoppedAttemptAnalysis.normalizedResidualScale
        (stochasticComplexityConstant h oracle params) confidence K :=
  Classical.choose_spec
    (exists_certificateOfScheduledRun run hK confidence confidence_pos
      confidence_lt_one X hX initial_mem h_region h_sample_meas)

end StoppedAttempt

end LALM.Correction

end

module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedAttemptPullback
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedEnergy
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedOutput
import Mathlib.MeasureTheory.Integral.Bochner.Basic

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace LALM.Correction

universe u v w

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {Ω' : Type w} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : Parameters h x₀ multiplier₀}

namespace StoppedAttemptAnalysis

variable {Q B b : ℕ+} {confidence : ℝ} {K : ℕ}
variable {X : Set (EuclideanSpace ℝ (Fin n))}
variable {hK : 2 ≤ K}

/-! Finite stopped certificates transport through measure-preserving noise maps. -/

/-- The clipped-gradient integrand commutes with a
measure-preserving stopped-attempt pullback. -/
theorem activeGradientErrorIntegrand_pullback
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) (k : ℕ) (ω : Ω') :
    activeGradientErrorIntegrand (StoppedAttempt.pullback attempt φ hφ) k ω =
      activeGradientErrorIntegrand attempt k (φ ω) := by
  unfold StoppedAttemptAnalysis.activeGradientErrorIntegrand
  by_cases hk : k < K
  · simp only [dif_pos hk, StoppedAttempt.pullback_state_apply, StoppedAttempt.batch_pullback]
  · simp only [dif_neg hk]

/-- The base-step integrand commutes with a
measure-preserving stopped-attempt pullback. -/
theorem activeBaseStepIntegrand_pullback
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) (k : ℕ) (ω : Ω') :
    activeBaseStepIntegrand (StoppedAttempt.pullback attempt φ hφ) k ω =
      activeBaseStepIntegrand attempt k (φ ω) := by
  unfold StoppedAttemptAnalysis.activeBaseStepIntegrand
  by_cases hk : k < K
  · simp only [dif_pos hk, StoppedAttempt.baseStep_pullback]
  · simp only [dif_neg hk]

/-- The displacement integrand commutes with a
measure-preserving stopped-attempt pullback. -/
theorem activeDisplacementIntegrand_pullback
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) (k : ℕ) (ω : Ω') :
    activeDisplacementIntegrand (StoppedAttempt.pullback attempt φ hφ) k ω =
      activeDisplacementIntegrand attempt k (φ ω) := by
  unfold StoppedAttemptAnalysis.activeDisplacementIntegrand
  by_cases hk : k < K
  · simp only [dif_pos hk, StoppedAttempt.point_pullback]
  · simp only [dif_neg hk]

/-- The analysis success event also pulls back under
    a measure-preserving stopped-attempt map. -/
theorem successEvent_pullback
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) :
    StoppedAttemptAnalysis.successEvent (StoppedAttempt.pullback attempt φ hφ) =
      φ ⁻¹' StoppedAttemptAnalysis.successEvent attempt := by
  rw [StoppedAttemptAnalysis.successEvent_eq_stoppedAttempt,
    StoppedAttemptAnalysis.successEvent_eq_stoppedAttempt]
  exact StoppedAttempt.successEvent_pullback attempt φ hφ

/-- The three stopped energies are invariant under a
measure-preserving pullback. -/
theorem stoppedEnergies_pullback
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) :
    stoppedGradientErrorEnergy (StoppedAttempt.pullback attempt φ hφ) =
        stoppedGradientErrorEnergy attempt ∧
      stoppedBaseStepEnergy (StoppedAttempt.pullback attempt φ hφ) =
        stoppedBaseStepEnergy attempt ∧
      stoppedDisplacementEnergy (StoppedAttempt.pullback attempt φ hφ) =
        stoppedDisplacementEnergy attempt := by
  have hIntegral (g : Ω → ℝ) (hg : Integrable g P) :
      (∫ ω', g (φ ω') ∂P') = ∫ ω, g ω ∂P := by
    have hgm : AEStronglyMeasurable g (Measure.map φ P') := by
      simpa only [hφ.map_eq] using hg.aestronglyMeasurable
    rw [← hφ.map_eq]
    exact (integral_map hφ.measurable.aemeasurable hgm).symm
  have hgradEq : stoppedGradientErrorEnergy (StoppedAttempt.pullback attempt φ hφ) =
      stoppedGradientErrorEnergy attempt := by
    unfold StoppedAttemptAnalysis.stoppedGradientErrorEnergy
    apply Finset.sum_congr rfl
    intro k hk
    rw [← hIntegral (activeGradientErrorIntegrand attempt k)
      (integrable_activeGradientErrorIntegrand attempt k)]
    congr 1
    funext ω'
    exact activeGradientErrorIntegrand_pullback attempt φ hφ k ω'
  have hbaseEq : stoppedBaseStepEnergy (StoppedAttempt.pullback attempt φ hφ) =
      stoppedBaseStepEnergy attempt := by
    unfold StoppedAttemptAnalysis.stoppedBaseStepEnergy
    apply Finset.sum_congr rfl
    intro k hk
    rw [← hIntegral (activeBaseStepIntegrand attempt k)
      (integrable_activeBaseStepIntegrand attempt k)]
    congr 1
    funext ω'
    exact activeBaseStepIntegrand_pullback attempt φ hφ k ω'
  have hdispEq : stoppedDisplacementEnergy (StoppedAttempt.pullback attempt φ hφ) =
      stoppedDisplacementEnergy attempt := by
    unfold StoppedAttemptAnalysis.stoppedDisplacementEnergy
    apply Finset.sum_congr rfl
    intro k hk
    rw [← hIntegral (activeDisplacementIntegrand attempt k)
      (integrable_activeDisplacementIntegrand attempt k)]
    congr 1
    funext ω'
    exact activeDisplacementIntegrand_pullback attempt φ hφ k ω'
  exact ⟨hgradEq, hbaseEq, hdispEq⟩

/-- The finite observable law is unchanged by a
measure-preserving pullback of the stopped attempt. -/
theorem finiteObservable_measure_pullback
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) :
    P'.map (stoppedAttemptFiniteObservable (StoppedAttempt.pullback attempt φ hφ)) =
      P.map (stoppedAttemptFiniteObservable attempt) := by
  have hobs : stoppedAttemptFiniteObservable (StoppedAttempt.pullback attempt φ hφ) =
      stoppedAttemptFiniteObservable attempt ∘ φ := by
    funext ω'
    exact StoppedAttempt.finiteObservable_pullback attempt φ hφ ω'
  rw [hobs, ← Measure.map_map (measurable_stoppedAttemptFiniteObservable attempt)
    hφ.measurable, hφ.map_eq]

/-- The reference product law used by the residual
numerator is invariant under a measure-preserving stopped-attempt pullback. -/
theorem outputMeasure_pullback
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) :
    stoppedAttemptOutputMeasure (StoppedAttempt.pullback attempt φ hφ) hK =
      stoppedAttemptOutputMeasure attempt hK := by
  rw [stoppedAttemptOutputMeasure_def, stoppedAttemptOutputMeasure_def,
    finiteObservable_measure_pullback attempt φ hφ]

/-- The success-restricted residual numerator is
invariant under a measure-preserving stopped-attempt pullback. -/
theorem successRestrictedResidualNumerator_pullback
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) :
    successRestrictedResidualNumerator (StoppedAttempt.pullback attempt φ hφ) hK =
      successRestrictedResidualNumerator attempt hK := by
  rw [successRestrictedResidualNumerator_def,
    successRestrictedResidualNumerator_def, outputMeasure_pullback attempt φ hφ]

namespace StoppedAttemptCertificate

/-- A stopped certificate admits a transported
certificate with the same declared aggregate residual scale along every
measure-preserving pullback of its noise space. -/
theorem exists_pullback_with_residualBound
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (certificate : StoppedAttemptCertificate attempt hK)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) :
    ∃ transported :
        StoppedAttemptCertificate (StoppedAttempt.pullback attempt φ hφ) hK,
      transported.residualPerSuccessBound = certificate.residualPerSuccessBound := by
  have hsuccess :
      P' (StoppedAttemptAnalysis.successEvent (StoppedAttempt.pullback attempt φ hφ)) =
        P (StoppedAttemptAnalysis.successEvent attempt) := by
    rw [StoppedAttemptAnalysis.successEvent_pullback attempt φ hφ]
    have hmap := Measure.map_apply (μ := P') hφ.measurable
      (StoppedAttemptAnalysis.measurableSet_successEvent attempt)
    calc
      P' (φ ⁻¹' StoppedAttemptAnalysis.successEvent attempt) =
          (Measure.map φ P') (StoppedAttemptAnalysis.successEvent attempt) := hmap.symm
      _ = P (StoppedAttemptAnalysis.successEvent attempt) := by rw [hφ.map_eq]
  refine ⟨{
    successProbability_lower := by simpa only [hsuccess] using certificate.successProbability_lower
    residualPerSuccessBound := certificate.residualPerSuccessBound
    successRestrictedResidual_le := by
      simpa only [StoppedAttemptAnalysis.successRestrictedResidualNumerator_pullback attempt φ hφ, hsuccess]
        using certificate.successRestrictedResidual_le }, ?_⟩
  rfl

/-- A stopped certificate admits a transported
certificate along every measure-preserving pullback of its noise space. -/
theorem pullback_nonempty
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (certificate : StoppedAttemptCertificate attempt hK)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) :
    Nonempty (StoppedAttemptCertificate (StoppedAttempt.pullback attempt φ hφ) hK) := by
  obtain ⟨transported, _hspec⟩ :=
    exists_pullback_with_residualBound attempt certificate φ hφ
  exact ⟨transported⟩

/-- A stopped certificate transports along every
measure-preserving pullback of its noise space. -/
noncomputable def pullback
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (certificate : StoppedAttemptCertificate attempt hK)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) :
    StoppedAttemptCertificate (StoppedAttempt.pullback attempt φ hφ) hK :=
  Classical.choose
    (exists_pullback_with_residualBound attempt certificate φ hφ)

/-- Transporting a stopped certificate preserves
its declared aggregate residual scale. -/
theorem pullback_residualPerSuccessBound
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (certificate : StoppedAttemptCertificate attempt hK)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) :
    (pullback attempt certificate φ hφ).residualPerSuccessBound =
      certificate.residualPerSuccessBound := by
  exact Classical.choose_spec
    (exists_pullback_with_residualBound attempt certificate φ hφ)

/-- Transporting a stopped certificate across an
equality of attempts preserves its declared aggregate residual scale. -/
theorem residualPerSuccessBound_transport
    {attempt₁ attempt₂ :
      StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X}
    (hAttempt : attempt₁ = attempt₂)
    (certificate : StoppedAttemptCertificate attempt₁ hK) :
    (hAttempt ▸ certificate).residualPerSuccessBound =
      certificate.residualPerSuccessBound := by
  cases hAttempt
  rfl

end StoppedAttemptCertificate

end StoppedAttemptAnalysis

end LALM.Correction

end

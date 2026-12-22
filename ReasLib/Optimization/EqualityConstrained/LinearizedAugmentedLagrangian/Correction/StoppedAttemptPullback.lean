/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedObservables
import ReasLib.Probability.Independence.MeasurePreserving
import Mathlib.Probability.HasLaw

/-!
# Pulling back corrected stopped LALM attempts

A measure-preserving map of probability spaces transports a finite corrected
attempt by composition of its oracle samples and stopped states. The samples
retain their oracle law and mutual independence, and each pre-batch state
remains independent of the fresh sample row.

The absorbing recursion and its padded primal, multiplier, and base-step
observables commute with the map. The terminal success event becomes its preimage.
-/

public section

open MeasureTheory
open scoped NNReal

namespace LALM.Correction

open _root_.LALM.Correction.StochasticRun.Localization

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

namespace StoppedAttempt

variable {Q B b : ℕ+} {confidence : ℝ} {K : ℕ}
variable {X : Set (EuclideanSpace ℝ (Fin n))}

/-- The latent oracle sample array of a stopped attempt, composed with a map of sample spaces. -/
@[expose] def pullSample
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (φ : Ω' → Ω) (k i : ℕ) (ω : Ω') : Ξ :=
  attempt.sample k i (φ ω)

/-- The finite stopped states of an attempt, composed with a map of sample spaces. -/
@[expose] def pullState
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (φ : Ω' → Ω) (k : Fin (K + 1)) (ω : Ω') :
    LocalizedPreBatchState h params X :=
  attempt.state k (φ ω)

omit [IsProbabilityMeasure P'] in
/-- Each pulled oracle coordinate is measurable. -/
private lemma measurable_pullSample
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) (k i : ℕ) :
    Measurable (pullSample attempt φ k i) := by
  exact (attempt.measurable_sample k i).comp hφ.measurable

omit [IsProbabilityMeasure P'] in
/-- Each pulled oracle coordinate retains the oracle
law. -/
private lemma pullSample_hasLaw
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) (k i : ℕ) :
    ProbabilityTheory.HasLaw (pullSample attempt φ k i) ν P' := by
  change ProbabilityTheory.HasLaw
    (fun ω ↦ attempt.sample k i (φ ω)) ν P'
  simpa only [Function.comp_def] using (attempt.hasLaw_sample k i).comp hφ.hasLaw

/-- The pulled latent sample array remains mutually
independent. -/
private lemma pullSample_iIndepFun
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) :
    ProbabilityTheory.iIndepFun
      (fun ki : ℕ × ℕ ↦ pullSample attempt φ ki.1 ki.2) P' := by
  have hMeasurable : AEMeasurable
      (fun (ω : Ω) (ki : ℕ × ℕ) ↦ attempt.sample ki.1 ki.2 ω) P := by
    apply AEMeasurable.of_eval
    intro ki
    exact (attempt.measurable_sample ki.1 ki.2).aemeasurable
  have hPull := attempt.independent_sample.comp_measurePreserving hφ hMeasurable
  change ProbabilityTheory.iIndepFun
    (fun (ki : ℕ × ℕ) (ω : Ω') ↦ attempt.sample ki.1 ki.2 (φ ω)) P'
  exact hPull

omit [IsProbabilityMeasure P'] in
/-- Each pulled stopped state is measurable. -/
private lemma measurable_pullState
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) (k : Fin (K + 1)) :
    Measurable (pullState attempt φ k) := by
  exact (attempt.measurable_state k).comp hφ.measurable

/-- A pulled stopped state remains independent of its
fresh pulled sample row. -/
private lemma pullState_indep_pullSample
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) (k : Fin K) :
    ProbabilityTheory.IndepFun (pullState attempt φ k.castSucc)
      (fun ω i ↦ pullSample attempt φ k i ω) P' := by
  have hState : AEMeasurable (attempt.state k.castSucc) P :=
    (attempt.measurable_state k.castSucc).aemeasurable
  have hBatch : AEMeasurable (fun (ω : Ω) (i : ℕ) ↦ attempt.sample k i ω) P := by
    apply AEMeasurable.of_eval
    intro i
    exact (attempt.measurable_sample k i).aemeasurable
  have hPull := (attempt.independent_state_sample k).comp_measurePreserving hφ hState hBatch
  change ProbabilityTheory.IndepFun
    (fun ω ↦ attempt.state k.castSucc (φ ω))
    (fun ω i ↦ attempt.sample k i (φ ω)) P'
  exact hPull

omit [MeasurableSpace Ω'] in
/-- The pulled finite state starts from the same
active initialized package. -/
private lemma pullState_zero
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (φ : Ω' → Ω) (ω : Ω') :
    pullState attempt φ ⟨0, Nat.zero_lt_succ K⟩ ω =
      Sum.inr (initialActivePreBatchState attempt.initial_mem
        attempt.region_condition) := by
  exact attempt.state_zero (φ ω)

omit [MeasurableSpace Ω'] in
/-- Every pulled finite successor uses the same
absorbing localized transition as its source attempt. -/
private lemma pullState_succ
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (φ : Ω' → Ω) (k : Fin K) (ω : Ω') :
    pullState attempt φ k.succ ω =
      canonicalLocalizedTransition h oracle params Q B b X
        attempt.region_condition k
        (pullState attempt φ k.castSucc ω,
          fun i ↦ pullSample attempt φ k i ω) := by
  exact attempt.state_succ k (φ ω)

/-- A stopped attempt can be transported to any probability
space mapping measure-preservingly to its original space. -/
noncomputable def pullback
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) :
    StoppedAttempt h oracle P' x₀ multiplier₀ params Q B b confidence K X :=
  { measurableSet_localization := attempt.measurableSet_localization
    initial_mem := attempt.initial_mem
    region_condition := attempt.region_condition
    sample := pullSample attempt φ
    measurable_sample := by as_aux_lemma => exact measurable_pullSample attempt φ hφ
    hasLaw_sample := by as_aux_lemma => exact pullSample_hasLaw attempt φ hφ
    independent_sample := by as_aux_lemma => exact pullSample_iIndepFun attempt φ hφ
    state := pullState attempt φ
    measurable_state := by as_aux_lemma => exact measurable_pullState attempt φ hφ
    independent_state_sample := by as_aux_lemma => exact pullState_indep_pullSample attempt φ hφ
    state_zero := by as_aux_lemma => exact pullState_zero attempt φ
    state_succ := by as_aux_lemma => exact pullState_succ attempt φ }

/-- The sample projection of a pulled stopped attempt
is composition with the probability-space map. -/
@[simp] theorem pullback_sample_apply
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P)
    (k i : ℕ) (ω : Ω') :
    (pullback attempt φ hφ).sample k i ω = attempt.sample k i (φ ω) :=
  by
    unfold pullback pullSample
    rfl

/-- The state projection of a pulled stopped attempt
is composition with the probability-space map. -/
@[simp] theorem pullback_state_apply
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P)
    (k : Fin (K + 1)) (ω : Ω') :
    (pullback attempt φ hφ).state k ω = attempt.state k (φ ω) :=
  by
    unfold pullback pullState
    rfl

/-- The batch of a pulled stopped attempt is the
source batch evaluated after the probability-space map. -/
@[simp] theorem batch_pullback
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P)
    (k : ℕ) (ω : Ω') :
    (pullback attempt φ hφ).batch k ω = attempt.batch k (φ ω) :=
  by
    funext i
    unfold StoppedAttempt.batch
    exact pullback_sample_apply attempt φ hφ k i ω

/-- The padded primal path of a pulled stopped
attempt is the pullback of the source primal path. -/
@[simp] theorem point_pullback
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P)
    (k : ℕ) (ω : Ω') :
    point (pullback attempt φ hφ) k ω = point attempt k (φ ω) := by
  induction k with
  | zero =>
      unfold StoppedAttempt.point
      rfl
  | succ k ih =>
      by_cases hk : k < K
      · unfold StoppedAttempt.point
        simp only [dite_eq_left hk, pullback_state_apply, batch_pullback, ih]
      · unfold StoppedAttempt.point
        simp only [dite_eq_right hk, ih]

/-- The padded multiplier path of a pulled stopped
attempt is the pullback of the source multiplier path. -/
@[simp] theorem multiplier_pullback
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P)
    (k : ℕ) (ω : Ω') :
    multiplier (pullback attempt φ hφ) k ω =
      multiplier attempt k (φ ω) := by
  induction k with
  | zero =>
      unfold StoppedAttempt.multiplier
      rfl
  | succ k ih =>
      by_cases hk : k < K
      · unfold StoppedAttempt.multiplier
        simp only [dite_eq_left hk, pullback_state_apply, batch_pullback, ih]
      · unfold StoppedAttempt.multiplier
        simp only [dite_eq_right hk, ih]

/-- The padded base step of a pulled stopped attempt
is the pullback of the source base step. -/
@[simp] theorem baseStep_pullback
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P)
    (k : ℕ) (ω : Ω') :
    baseStep (pullback attempt φ hφ) k ω = baseStep attempt k (φ ω) := by
  unfold StoppedAttempt.baseStep
  by_cases hk : k < K
  · simp only [dite_eq_left hk, pullback_state_apply, batch_pullback]
  · simp only [dite_eq_right hk]

/-- Transporting a stopped attempt along a measure-preserving
map transports its complete finite observable by ordinary composition. -/
@[simp] theorem finiteObservable_pullback
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) (ω : Ω') :
    stoppedAttemptFiniteObservable (pullback attempt φ hφ) ω =
      stoppedAttemptFiniteObservable attempt (φ ω) := by
  unfold LALM.Correction.stoppedAttemptFiniteObservable
  simp only [pullback_sample_apply, point_pullback, multiplier_pullback, baseStep_pullback]

/-- The terminal active success event commutes with
    a measure-preserving pullback. -/
theorem successEvent_pullback
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (φ : Ω' → Ω) (hφ : MeasurePreserving φ P' P) :
    StoppedAttempt.successEvent (pullback attempt φ hφ) =
      φ ⁻¹' StoppedAttempt.successEvent attempt := by
  ext ω
  change activeAt (pullback attempt φ hφ) K ω ↔ activeAt attempt K (φ ω)
  unfold activeAt activeIndicator
  simp only [dite_eq_left (Nat.le_refl K), pullback_state_apply]

end StoppedAttempt

end LALM.Correction

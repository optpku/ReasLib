module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedEnergy
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.LocalizedObservables
import ReasLib.Data.Finset.BlockPrefixes
import ReasLib.Probability.Independence.IntegralBound
import ReasLib.Optimization.Algorithms.SPIDER.BatchMoments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SPIDER estimator bounds for finite corrected attempts

Independence from the fresh batch lets statewise moment estimates bound the
active raw gradient error. A refresh resets its mean square to at most the
noise variance divided by the refresh batch size. Between refreshes, the
bound accumulates squared displacements scaled by the oracle's squared
mean-square Lipschitz constant divided by the inner batch size.

Clipping contracts the error. Summing over the finite horizon and comparing
corrected displacements with base steps bounds the stopped clipped error energy
by the refresh noise budget plus a multiple of the stopped base-step energy.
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

/-- A stopped attempt's active raw-gradient error
square, expressed directly through its finite pre-batch state and fresh row. -/
@[expose] noncomputable def activeRawGradientErrorIntegrand
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (omega : Ω) : ℝ :=
  if hk : k < K then
    localizedRawGradientErrorObservable h oracle params Q B b X k
      (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega,
        attempt.batch k omega)
  else 0

/-- The finite active raw-gradient mean square is
the integral of the stopped raw-error observable. -/
@[expose] noncomputable def activeRawGradientErrorMeanSquare
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) : ℝ :=
  ∫ omega, activeRawGradientErrorIntegrand attempt k omega ∂P

/-- Every finite active raw-gradient error
integrand is pointwise nonnegative. -/
theorem activeRawGradientErrorIntegrand_nonneg
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (omega : Ω) :
    0 ≤ activeRawGradientErrorIntegrand attempt k omega := by
  unfold activeRawGradientErrorIntegrand
  split
  · rw [localizedRawGradientErrorObservable_apply]
    cases attempt.state _ omega with
    | inl inactive => exact le_rfl
    | inr active => exact sq_nonneg _
  · exact le_rfl

/-- Every finite active raw-gradient error
integrand is measurable. -/
theorem measurable_activeRawGradientErrorIntegrand
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) :
    Measurable (activeRawGradientErrorIntegrand attempt k) := by
  by_cases hk : k < K
  · have heq : activeRawGradientErrorIntegrand attempt k =
        localizedRawGradientErrorObservable h oracle params Q B b X k ∘
          fun omega ↦
            (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega,
              attempt.batch k omega) := by
      funext omega
      rw [activeRawGradientErrorIntegrand, dite_eq_left hk]
      rfl
    rw [heq]
    exact (measurable_localizedRawGradientErrorObservable
      h oracle params Q B b X k).comp
        ((attempt.measurable_state ⟨k, Nat.lt_succ_of_lt hk⟩).prodMk
          (StoppedAttempt.measurable_batch attempt k))
  · have heq : activeRawGradientErrorIntegrand attempt k =
        fun _ : Ω ↦ (0 : ℝ) := by
      funext omega
      rw [activeRawGradientErrorIntegrand, dite_eq_right hk]
    rw [heq]
    exact measurable_const

/-- On an active finite state, the raw-error
integrand is the squared padded raw estimate error at the stopped point. -/
theorem activeRawGradientErrorIntegrand_eq_rawEstimate
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (omega : Ω) (hk : k < K)
    (a : ActivePreBatchState h params X)
    (ha : attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega = Sum.inr a) :
    activeRawGradientErrorIntegrand attempt k omega =
      ‖attempt.rawEstimate k omega - gradient f (attempt.point k omega)‖ ^ 2 := by
  have hx := canonicalActivePoint_mem_region attempt.region_condition
    (a, attempt.batch k omega)
  have hraw := StoppedAttempt.activeState_rawEstimate_at
    attempt k omega hk a ha
  have hpoint := StoppedAttempt.activeState_current_eq_point
    attempt k omega (Nat.le_of_lt hk) a ha
  rw [activeRawGradientErrorIntegrand, dite_eq_left hk,
    localizedRawGradientErrorObservable_apply, ha]
  dsimp
  rw [h.objectiveGradientExtension_eq hx, ← hraw, hpoint]

/-- Statewise fresh-batch bounds transfer through
the finite stopped-state independence field to the actual raw-error moment. -/
theorem activeRawGradientErrorMeanSquare_le_of_sectionBounds
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (hk : k < K)
    (C : LocalizedPreBatchState h params X → ℝ)
    (hsection : ∀ s, Integrable (fun batch ↦
      localizedRawGradientErrorObservable h oracle params Q B b X k
        (s, batch)) (P.map (attempt.batch k)))
    (hC : Integrable C
      (P.map (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩)))
    (hbound : ∀ s,
      (∫ batch, localizedRawGradientErrorObservable h oracle params Q B b X k
          (s, batch) ∂P.map (attempt.batch k)) ≤ C s) :
    Integrable (activeRawGradientErrorIntegrand attempt k) P ∧
      activeRawGradientErrorMeanSquare attempt k ≤
        ∫ s, C s ∂P.map
          (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩) := by
  have hstate : AEMeasurable
      (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩) P :=
    (attempt.measurable_state ⟨k, Nat.lt_succ_of_lt hk⟩).aemeasurable
  have hbatch : AEMeasurable (attempt.batch k) P :=
    (StoppedAttempt.measurable_batch attempt k).aemeasurable
  have hindependent : ProbabilityTheory.IndepFun
      (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩)
      (attempt.batch k) P := by
    have hbatch_eq : attempt.batch k =
        (fun omega i ↦ attempt.sample k i omega) := by
      funext omega i
      rfl
    rw [hbatch_eq]
    simpa only [Fin.castSucc_mk] using
      attempt.independent_state_sample ⟨k, hk⟩
  have hnonnegative : ∀ z :
      LocalizedPreBatchState h params X × (ℕ → Ξ),
      0 ≤ localizedRawGradientErrorObservable
        h oracle params Q B b X k z := by
    rintro ⟨s, batch⟩
    rw [localizedRawGradientErrorObservable_apply]
    cases s with
    | inl inactive => exact le_rfl
    | inr active => exact sq_nonneg _
  have hpair :=
    ProbabilityTheory.IndepFun.integrable_comp_pair_and_integral_le
      (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩)
      (attempt.batch k)
      (localizedRawGradientErrorObservable h oracle params Q B b X k) C
      hindependent hstate hbatch
      (measurable_localizedRawGradientErrorObservable
        h oracle params Q B b X k).aemeasurable
      hnonnegative (Filter.Eventually.of_forall hsection) hC
      (Filter.Eventually.of_forall hbound)
  have hidentify : (fun omega ↦
      localizedRawGradientErrorObservable h oracle params Q B b X k
        (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega,
          attempt.batch k omega)) =ᵐ[P]
      activeRawGradientErrorIntegrand attempt k :=
    Filter.Eventually.of_forall fun omega ↦ by
      rw [activeRawGradientErrorIntegrand, dite_eq_left hk]
  refine ⟨hpair.1.congr hidentify, ?_⟩
  rw [activeRawGradientErrorMeanSquare, ← integral_congr_ae hidentify]
  exact hpair.2

/-- A finite stopped refresh has integrable active
raw error and resets its mean square to the large-batch variance scale. -/
theorem activeRawGradientError_refresh
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (hk : k < K) (hrefresh : k % Q = 0) :
    Integrable (activeRawGradientErrorIntegrand attempt k) P ∧
      activeRawGradientErrorMeanSquare attempt k ≤
        (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) := by
  classical
  have hbatch : AEMeasurable (attempt.batch k) P :=
    (StoppedAttempt.measurable_batch attempt k).aemeasurable
  have hbatchIndependent : ProbabilityTheory.iIndepFun (attempt.sample k) P := by
    have hinjective : Function.Injective (fun i : ℕ ↦ (k, i)) := by
      intro i j hij
      exact congrArg Prod.snd hij
    simpa only using attempt.independent_sample.precomp hinjective
  have hsection : ∀ s : LocalizedPreBatchState h params X,
      Integrable (fun batch ↦
        localizedRawGradientErrorObservable h oracle params Q B b X k
          (s, batch)) (P.map (attempt.batch k)) := by
    intro s
    have hsectionMeasurable : Measurable (fun batch ↦
        localizedRawGradientErrorObservable h oracle params Q B b X k
          (s, batch)) :=
      (measurable_localizedRawGradientErrorObservable
        h oracle params Q B b X k).comp
          (measurable_const.prodMk measurable_id)
    cases s with
    | inl inactive =>
        simpa only [localizedRawGradientErrorObservable_apply] using
          (integrable_const (μ := P.map (attempt.batch k)) (0 : ℝ))
    | inr active =>
        have hcurrent : active.1.1 ∈ h.region :=
          attempt.region_condition.thickening_subset
            (Metric.self_subset_cthickening X active.current_mem)
        have hfixed :=
          SPIDER.refreshBatchMeanSquare_le
            (oracle := oracle) active.1.1 hcurrent (attempt.sample k) B
            (attempt.hasLaw_sample k) hbatchIndependent
        have hgradient := h.objectiveGradientExtension_eq hcurrent
        refine (integrable_map_measure
          hsectionMeasurable.aestronglyMeasurable hbatch).2 ?_
        simpa only [Function.comp_def,
          localizedRawGradientErrorObservable_of_refresh, hrefresh,
          hgradient, StoppedAttempt.batch] using hfixed.1
  have hbound : ∀ s : LocalizedPreBatchState h params X,
      (∫ batch, localizedRawGradientErrorObservable h oracle params Q B b X k
          (s, batch) ∂P.map (attempt.batch k)) ≤
        (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) := by
    intro s
    have hsectionMeasurable : Measurable (fun batch ↦
        localizedRawGradientErrorObservable h oracle params Q B b X k
          (s, batch)) :=
      (measurable_localizedRawGradientErrorObservable
        h oracle params Q B b X k).comp
          (measurable_const.prodMk measurable_id)
    cases s with
    | inl inactive =>
        simp only [localizedRawGradientErrorObservable_apply, integral_zero]
        positivity
    | inr active =>
        have hcurrent : active.1.1 ∈ h.region :=
          attempt.region_condition.thickening_subset
            (Metric.self_subset_cthickening X active.current_mem)
        have hfixed :=
          SPIDER.refreshBatchMeanSquare_le
            (oracle := oracle) active.1.1 hcurrent (attempt.sample k) B
            (attempt.hasLaw_sample k) hbatchIndependent
        have hgradient := h.objectiveGradientExtension_eq hcurrent
        rw [integral_map hbatch hsectionMeasurable.aestronglyMeasurable]
        simpa only [Function.comp_apply,
          localizedRawGradientErrorObservable_of_refresh, hrefresh,
          hgradient, StoppedAttempt.batch] using hfixed.2
  have hstate : AEMeasurable
      (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩) P :=
    (attempt.measurable_state ⟨k, Nat.lt_succ_of_lt hk⟩).aemeasurable
  have hbridge := activeRawGradientErrorMeanSquare_le_of_sectionBounds
    attempt k hk (fun _ ↦ (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ))
      hsection (integrable_const _) hbound
  refine ⟨hbridge.1, hbridge.2.trans_eq ?_⟩
  rw [integral_const, Measure.real,
    Measure.map_apply_of_aemeasurable hstate MeasurableSet.univ]
  simp only [Set.preimage_univ, measure_univ, ENNReal.toReal_one, one_smul]

/-- The localized update bound of a finite stopped
state is controlled by the preceding raw error and corrected displacement. -/
theorem localizedUpdateConditionalBound_state_le
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (hk : k < K) (hkpos : 0 < k) (omega : Ω) :
    localizedUpdateConditionalBound h oracle params b X
        (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega) ≤
      activeRawGradientErrorIntegrand attempt (k - 1) omega +
        (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
          activeDisplacementIntegrand attempt (k - 1) omega := by
  have hkPrev : k - 1 < K := by omega
  by_cases hactive : StoppedAttempt.activeAt attempt k omega
  · obtain ⟨a, ha⟩ :=
      (StoppedAttempt.activeAt_iff_state attempt k omega
        (Nat.le_of_lt hk)).mp hactive
    have hprevActive := StoppedAttempt.activeAt_of_le attempt omega (k - 1) k
      (Nat.sub_le k 1) (Nat.le_of_lt hk) hactive
    obtain ⟨aPrev, hPrevState⟩ :=
      (StoppedAttempt.activeAt_iff_state attempt (k - 1) omega
        (Nat.le_of_lt hkPrev)).mp hprevActive
    have hrawPrev := activeRawGradientErrorIntegrand_eq_rawEstimate
      attempt (k - 1) omega hkPrev aPrev hPrevState
    have hstored := StoppedAttempt.activeState_rawEstimate_eq_rawEstimate
      attempt k omega (Nat.le_of_lt hk) a ha
    have hpointPrev := StoppedAttempt.activeState_previous_eq_point
      attempt k omega (Nat.le_of_lt hk) a ha
    have hpointCurrent := StoppedAttempt.activeState_current_eq_point
      attempt k omega (Nat.le_of_lt hk) a ha
    have hkne : k ≠ 0 := Nat.ne_of_gt hkpos
    have hpredSucc : k - 1 + 1 = k := by omega
    rw [ha, localizedUpdateConditionalBound_apply]
    dsimp
    rw [hstored, ite_eq_right hkne, hpointPrev, hpointCurrent]
    rw [hrawPrev, activeDisplacementIntegrand, dite_eq_left hkPrev, hpredSucc]
  · have hrightNonneg :
        0 ≤ activeRawGradientErrorIntegrand attempt (k - 1) omega +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            activeDisplacementIntegrand attempt (k - 1) omega := by
      exact add_nonneg
        (activeRawGradientErrorIntegrand_nonneg attempt (k - 1) omega)
        (mul_nonneg (by positivity)
          (activeDisplacementIntegrand_nonneg attempt (k - 1) omega))
    rw [StoppedAttempt.activeAt_iff_state attempt k omega
      (Nat.le_of_lt hk)] at hactive
    cases hstate : attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega with
    | inl inactive =>
        rw [localizedUpdateConditionalBound_apply]
        exact hrightNonneg
    | inr active =>
        exact (hactive ⟨active, hstate⟩).elim

/-- The finite localized conditional update bound is
integrable after composing it with the stopped state. -/
theorem integrable_localizedUpdateConditionalBound_comp
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (hk : k < K) (hkpos : 0 < k)
    (hprevious : Integrable
      (activeRawGradientErrorIntegrand attempt (k - 1)) P) :
    Integrable (fun omega ↦
      localizedUpdateConditionalBound h oracle params b X
        (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega)) P := by
  have hstateMeasurable : Measurable
      (fun omega ↦ localizedUpdateConditionalBound h oracle params b X
        (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega)) :=
    (measurable_localizedUpdateConditionalBound h oracle params b X).comp
      (attempt.measurable_state ⟨k, Nat.lt_succ_of_lt hk⟩)
  have hdisplacement := integrable_activeDisplacementIntegrand
    attempt (k - 1)
  have hscaled : Integrable (fun omega ↦
      (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
        activeDisplacementIntegrand attempt (k - 1) omega) P :=
    hdisplacement.const_mul
      ((oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ))
  have hmajorant : Integrable (fun omega ↦
      activeRawGradientErrorIntegrand attempt (k - 1) omega +
        (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
          activeDisplacementIntegrand attempt (k - 1) omega) P :=
    hprevious.add hscaled
  refine Integrable.mono_nonneg hmajorant
    hstateMeasurable.aestronglyMeasurable ?_ ?_
  · exact Filter.Eventually.of_forall fun omega ↦
      localizedUpdateConditionalBound_nonneg
        (oracle := oracle)
        (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega)
  · exact Filter.Eventually.of_forall fun omega ↦
      localizedUpdateConditionalBound_state_le attempt k hk hkpos omega

/-- Integrating the finite localized update bound is
controlled by the preceding raw-error and displacement moments. -/
theorem integral_localizedUpdateConditionalBound_map_le
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (hk : k < K) (hkpos : 0 < k)
    (hprevious : Integrable
      (activeRawGradientErrorIntegrand attempt (k - 1)) P) :
    (∫ s, localizedUpdateConditionalBound h oracle params b X s ∂P.map
        (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩)) ≤
      activeRawGradientErrorMeanSquare attempt (k - 1) +
        (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
          ∫ omega, activeDisplacementIntegrand attempt (k - 1) omega ∂P := by
  have hstate : AEMeasurable
      (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩) P :=
    (attempt.measurable_state ⟨k, Nat.lt_succ_of_lt hk⟩).aemeasurable
  have hcomp := integrable_localizedUpdateConditionalBound_comp
    attempt k hk hkpos hprevious
  have hdisplacement := integrable_activeDisplacementIntegrand
    attempt (k - 1)
  have hscaled : Integrable (fun omega ↦
      (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
        activeDisplacementIntegrand attempt (k - 1) omega) P :=
    hdisplacement.const_mul
      ((oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ))
  have hmajorant : Integrable (fun omega ↦
      activeRawGradientErrorIntegrand attempt (k - 1) omega +
        (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
          activeDisplacementIntegrand attempt (k - 1) omega) P :=
    hprevious.add hscaled
  calc
    (∫ s, localizedUpdateConditionalBound h oracle params b X s ∂P.map
        (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩)) =
        ∫ omega, localizedUpdateConditionalBound h oracle params b X
          (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega) ∂P :=
      integral_map hstate
        ((measurable_localizedUpdateConditionalBound h oracle params b X).aestronglyMeasurable :
          AEStronglyMeasurable (localizedUpdateConditionalBound h oracle params b X)
            (P.map (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩)))
    _ ≤ ∫ omega,
        (activeRawGradientErrorIntegrand attempt (k - 1) omega +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            activeDisplacementIntegrand attempt (k - 1) omega) ∂P :=
      integral_mono hcomp hmajorant fun omega ↦
        localizedUpdateConditionalBound_state_le attempt k hk hkpos omega
    _ = activeRawGradientErrorMeanSquare attempt (k - 1) +
        (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
          ∫ omega, activeDisplacementIntegrand attempt (k - 1) omega ∂P := by
      rw [integral_add hprevious hscaled, integral_const_mul,
        activeRawGradientErrorMeanSquare]

/-- A finite nonrefresh step adds at most one
mean-square-Lipschitz displacement innovation to the preceding active error. -/
theorem activeRawGradientError_update
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (hk : k < K) (hupdate : k % Q ≠ 0)
    (hprevious : Integrable
      (activeRawGradientErrorIntegrand attempt (k - 1)) P) :
    Integrable (activeRawGradientErrorIntegrand attempt k) P ∧
      activeRawGradientErrorMeanSquare attempt k ≤
        activeRawGradientErrorMeanSquare attempt (k - 1) +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            ∫ omega, activeDisplacementIntegrand attempt (k - 1) omega ∂P := by
  classical
  have hkpos : 0 < k :=
    Nat.pos_of_ne_zero fun hkZero ↦ hupdate (by simp only [hkZero, Nat.zero_mod])
  have hbatchIndependent : ProbabilityTheory.iIndepFun (attempt.sample k) P := by
    have hinjective : Function.Injective (fun i : ℕ ↦ (k, i)) := by
      intro i j hij
      exact congrArg Prod.snd hij
    simpa only using attempt.independent_sample.precomp hinjective
  have hsection : ∀ s : LocalizedPreBatchState h params X,
      Integrable (fun batch ↦
        localizedRawGradientErrorObservable h oracle params Q B b X k
          (s, batch)) (P.map (attempt.batch k)) := by
    intro s
    have hsectionMeasurable : Measurable (fun batch ↦
        localizedRawGradientErrorObservable h oracle params Q B b X k
          (s, batch)) :=
      (measurable_localizedRawGradientErrorObservable
        h oracle params Q B b X k).comp
          (measurable_const.prodMk measurable_id)
    cases s with
    | inl inactive =>
        simpa only [localizedRawGradientErrorObservable_apply] using
          (integrable_const (μ := P.map (attempt.batch k)) (0 : ℝ))
    | inr active =>
        have hcurrent : active.1.1 ∈ h.region :=
          attempt.region_condition.thickening_subset
            (Metric.self_subset_cthickening X active.current_mem)
        have hfixed :=
          SPIDER.updateBatchMeanSquare_le
            (oracle := oracle) active.1.1 hcurrent active.1.2.1
            active.previous_mem_region
            (active.1.2.2.2 - gradient f active.1.2.1)
            (attempt.sample k) b (attempt.hasLaw_sample k) hbatchIndependent
        have hgradient := h.objectiveGradientExtension_eq hcurrent
        refine (integrable_map_measure
          hsectionMeasurable.aestronglyMeasurable
          (StoppedAttempt.measurable_batch attempt k).aemeasurable).2 ?_
        refine hfixed.1.congr (Filter.Eventually.of_forall fun omega ↦ ?_)
        change _ = localizedRawGradientErrorObservable h oracle params Q B b X k
          (Sum.inr active, fun i ↦ attempt.sample k i omega)
        rw [localizedRawGradientErrorObservable_of_update active _ k hupdate,
          hgradient]
  have hbound : ∀ s : LocalizedPreBatchState h params X,
      (∫ batch, localizedRawGradientErrorObservable h oracle params Q B b X k
          (s, batch) ∂P.map (attempt.batch k)) ≤
        localizedUpdateConditionalBound h oracle params b X s := by
    intro s
    have hsectionMeasurable : Measurable (fun batch ↦
        localizedRawGradientErrorObservable h oracle params Q B b X k
          (s, batch)) :=
      (measurable_localizedRawGradientErrorObservable
        h oracle params Q B b X k).comp
          (measurable_const.prodMk measurable_id)
    cases s with
    | inl inactive =>
        simp only [localizedRawGradientErrorObservable_apply,
          localizedUpdateConditionalBound_apply, integral_zero]
        exact le_rfl
    | inr active =>
        have hcurrent : active.1.1 ∈ h.region :=
          attempt.region_condition.thickening_subset
            (Metric.self_subset_cthickening X active.current_mem)
        have hfixed :=
          SPIDER.updateBatchMeanSquare_le
            (oracle := oracle) active.1.1 hcurrent active.1.2.1
            active.previous_mem_region
            (active.1.2.2.2 - gradient f active.1.2.1)
            (attempt.sample k) b (attempt.hasLaw_sample k) hbatchIndependent
        have hgradient := h.objectiveGradientExtension_eq hcurrent
        rw [integral_map (StoppedAttempt.measurable_batch attempt k).aemeasurable
          hsectionMeasurable.aestronglyMeasurable,
          localizedUpdateConditionalBound_apply]
        rw [integral_congr_ae (Filter.Eventually.of_forall fun omega ↦
          localizedRawGradientErrorObservable_of_update active
            (attempt.batch k omega) k hupdate), hgradient]
        exact hfixed.2
  have hCcomp := integrable_localizedUpdateConditionalBound_comp
    attempt k hk hkpos hprevious
  have hCmap : Integrable (localizedUpdateConditionalBound h oracle params b X)
      (P.map (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩)) :=
    (integrable_map_measure (μ := P)
      (measurable_localizedUpdateConditionalBound h oracle params b X).aestronglyMeasurable
      (attempt.measurable_state ⟨k, Nat.lt_succ_of_lt hk⟩).aemeasurable).mpr hCcomp
  have hbridge := activeRawGradientErrorMeanSquare_le_of_sectionBounds
    attempt k hk (localizedUpdateConditionalBound h oracle params b X)
    hsection hCmap hbound
  exact ⟨hbridge.1, hbridge.2.trans
    (integral_localizedUpdateConditionalBound_map_le
      attempt k hk hkpos hprevious)⟩

/-- The finite active raw SPIDER error accumulates
only displacement innovations since its most recent refresh index. -/
theorem activeRawGradientError_le_lastRefresh
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (hk : k < K) :
    Integrable (activeRawGradientErrorIntegrand attempt k) P ∧
      activeRawGradientErrorMeanSquare attempt k ≤
        (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            ∑ j ∈ Finset.Ico (k - k % Q) k,
              ∫ omega, activeDisplacementIntegrand attempt j omega ∂P := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
      by_cases hrefresh : k % Q = 0
      · have hone := activeRawGradientError_refresh attempt k
          hk hrefresh
        refine ⟨hone.1, ?_⟩
        simpa only [hrefresh, Nat.sub_zero, Finset.Ico_self,
          Finset.sum_empty, mul_zero, add_zero] using hone.2
      · have hkPositive : 0 < k :=
          Nat.pos_of_ne_zero fun hkZero ↦
            hrefresh (by simp only [hkZero, Nat.zero_mod])
        have hkPredSucc : k - 1 + 1 = k := by omega
        have hprevious := ih (k - 1) (by omega) (by omega)
        have hone := activeRawGradientError_update attempt k hk hrefresh hprevious.1
        refine ⟨hone.1, ?_⟩
        have hQGtOne : 1 < (Q : ℕ) := by
          have hQPositive : 0 < (Q : ℕ) := Q.pos
          by_contra hnot
          have hQeq : (Q : ℕ) = 1 := by omega
          exact hrefresh (by rw [hQeq, Nat.mod_one])
        have hmodSucc :
            k % Q = ((k - 1) % Q + 1) % Q := by
          conv_lhs => rw [← hkPredSucc]
          rw [Nat.add_mod, Nat.mod_eq_of_lt hQGtOne]
        have hpreviousRemainderSucc : (k - 1) % Q + 1 < Q := by
          have hpreviousModLt : (k - 1) % Q < Q := Nat.mod_lt (k - 1) Q.pos
          by_contra hnot
          have heq : (k - 1) % Q + 1 = Q := by omega
          apply hrefresh
          rw [hmodSucc, heq, Nat.mod_self]
        have hkModSucc : k % Q = (k - 1) % Q + 1 := by
          rw [hmodSucc, Nat.mod_eq_of_lt hpreviousRemainderSucc]
        have hblockStart : k - k % Q = (k - 1) - (k - 1) % Q := by
          omega
        have hstart_le : k - k % Q ≤ k - 1 := by
          have hkModPositive : 0 < k % Q := Nat.pos_of_ne_zero hrefresh
          omega
        have hblockSum :
            (∑ j ∈ Finset.Ico (k - k % Q) k,
                ∫ omega, activeDisplacementIntegrand attempt j omega ∂P) =
              (∑ j ∈ Finset.Ico ((k - 1) - (k - 1) % Q) (k - 1),
                  ∫ omega, activeDisplacementIntegrand attempt j omega ∂P) +
                ∫ omega, activeDisplacementIntegrand attempt (k - 1) omega ∂P := by
          calc
            (∑ j ∈ Finset.Ico (k - k % Q) k,
                ∫ omega, activeDisplacementIntegrand attempt j omega ∂P) =
                ∑ j ∈ Finset.Ico (k - k % Q) ((k - 1) + 1),
                  ∫ omega, activeDisplacementIntegrand attempt j omega ∂P := by
                    rw [hkPredSucc]
            _ = (∑ j ∈ Finset.Ico (k - k % Q) (k - 1),
                  ∫ omega, activeDisplacementIntegrand attempt j omega ∂P) +
                ∫ omega, activeDisplacementIntegrand attempt (k - 1) omega ∂P :=
              Finset.sum_Ico_succ_top hstart_le _
            _ = (∑ j ∈ Finset.Ico ((k - 1) - (k - 1) % Q) (k - 1),
                  ∫ omega, activeDisplacementIntegrand attempt j omega ∂P) +
                ∫ omega, activeDisplacementIntegrand attempt (k - 1) omega ∂P := by
              rw [hblockStart]
        calc
          activeRawGradientErrorMeanSquare attempt k ≤
              activeRawGradientErrorMeanSquare attempt (k - 1) +
                (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
                  ∫ omega, activeDisplacementIntegrand attempt (k - 1) omega ∂P :=
            hone.2
          _ ≤ ((oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
                (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
                  ∑ j ∈ Finset.Ico ((k - 1) - (k - 1) % Q) (k - 1),
                    ∫ omega, activeDisplacementIntegrand attempt j omega ∂P) +
              (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
                ∫ omega, activeDisplacementIntegrand attempt (k - 1) omega ∂P := by
            exact add_le_add hprevious.2 le_rfl
          _ = (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
                (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
                  ∑ j ∈ Finset.Ico (k - k % Q) k,
                    ∫ omega, activeDisplacementIntegrand attempt j omega ∂P := by
            rw [hblockSum]
            ring

/-- Every finite stopped raw-gradient error square is integrable, including the
zero branch at and beyond the horizon. -/
theorem integrable_activeRawGradientErrorIntegrand
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) :
    Integrable (activeRawGradientErrorIntegrand attempt k) P := by
  by_cases hk : k < K
  · exact (activeRawGradientError_le_lastRefresh attempt k hk).1
  · have heq : activeRawGradientErrorIntegrand attempt k = fun _ : Ω ↦ (0 : ℝ) := by
      funext omega
      simp only [LALM.Correction.StoppedAttemptAnalysis.activeRawGradientErrorIntegrand,
        dite_eq_right hk]
    rw [heq]
    exact integrable_const _

/-- Clipping contracts the finite stopped gradient error square pointwise. Both
error squares vanish on inactive states and at and beyond the horizon. -/
theorem activeGradientErrorIntegrand_le_raw
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (omega : Ω) :
    activeGradientErrorIntegrand attempt k omega ≤
      activeRawGradientErrorIntegrand attempt k omega := by
  by_cases hk : k < K
  · simp only [LALM.Correction.StoppedAttemptAnalysis.activeGradientErrorIntegrand,
      LALM.Correction.StoppedAttemptAnalysis.activeRawGradientErrorIntegrand,
      dite_eq_left hk]
    cases hstate : attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega with
    | inl inactive =>
        simp [localizedRawGradientErrorObservable_apply]
    | inr active =>
        have hx : active.1.1 ∈ h.region :=
          canonicalActivePoint_mem_region attempt.region_condition
            (active, attempt.batch k omega)
        have hgradient : ‖gradient f active.1.1‖ ≤ h.gradientBound :=
          h.norm_gradient_le active.1.1 hx
        have hclip := SPIDER.norm_clip_sub_le h.gradientBound
          (canonicalRawEstimateAt oracle Q B b k active.1
            (attempt.batch k omega)) (gradient f active.1.1)
          hgradient
        dsimp
        rw [localizedRawGradientErrorObservable_apply]
        simp only [h.objectiveGradientExtension_eq hx]
        exact pow_le_pow_left₀ (norm_nonneg _) hclip 2
  · simp only [LALM.Correction.StoppedAttemptAnalysis.activeGradientErrorIntegrand,
      LALM.Correction.StoppedAttemptAnalysis.activeRawGradientErrorIntegrand,
      dite_eq_right hk]
    exact le_rfl

/-- The clipped stopped gradient-error mean square is bounded by the raw
estimator's mean square at every index. -/
theorem integral_activeGradientErrorIntegrand_le_raw
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) :
    (∫ omega, activeGradientErrorIntegrand attempt k omega ∂P) ≤
      activeRawGradientErrorMeanSquare attempt k := by
  have hraw := integrable_activeRawGradientErrorIntegrand attempt k
  have hclip := integrable_activeGradientErrorIntegrand attempt k
  simp only [LALM.Correction.StoppedAttemptAnalysis.activeRawGradientErrorMeanSquare]
  exact integral_mono hclip hraw
    (activeGradientErrorIntegrand_le_raw attempt k)

/-- The finite stopped clipped-gradient error energy is bounded by the SPIDER
refresh noise budget plus the stopped base-step energy scaled by the refresh
period, mean-square Lipschitz constant, displacement factor, and batch size.
The bound uses only the coordinates before the finite horizon. -/
theorem stoppedGradientErrorEnergy_le_scaledBaseStep
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) :
    stoppedGradientErrorEnergy attempt ≤
      (K : ℝ) * (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
        ((Q : ℝ) * (oracle.meanSquareLipschitz : ℝ) ^ 2 *
            displacementFactor h params.delta ^ 2 / (b : ℝ)) *
          stoppedBaseStepEnergy attempt := by
  classical
  have hactiveBound (k : ℕ) (hk : k < K) :
      (∫ omega, activeGradientErrorIntegrand attempt k omega ∂P) ≤
        (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            ∑ j ∈ Finset.Ico (k - k % Q) k,
              ∫ omega, activeDisplacementIntegrand attempt j omega ∂P := by
    exact (integral_activeGradientErrorIntegrand_le_raw attempt k).trans
      (activeRawGradientError_le_lastRefresh attempt k hk).2
  have hblockCount := Finset.sum_blockPrefixes_le
    (fun j ↦ ∫ omega, activeDisplacementIntegrand attempt j omega ∂P)
    (fun j ↦ integral_nonneg fun omega ↦
      activeDisplacementIntegrand_nonneg attempt j omega) Q K Q.pos
  have hdisplacement := stoppedDisplacementEnergy_le_scaledBaseStep attempt
  have hvarianceCoefficient :
      0 ≤ (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) := by
    positivity
  have hblockCoefficient :
      0 ≤ (Q : ℝ) * ((oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) hvarianceCoefficient
  unfold stoppedGradientErrorEnergy
  calc
    ∑ k ∈ Finset.range K,
        ∫ omega, activeGradientErrorIntegrand attempt k omega ∂P ≤
        ∑ k ∈ Finset.range K,
          ((oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
            (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
              ∑ j ∈ Finset.Ico (k - k % Q) k,
                ∫ omega, activeDisplacementIntegrand attempt j omega ∂P) := by
      exact Finset.sum_le_sum fun k hk ↦
        hactiveBound k (Finset.mem_range.mp hk)
    _ = (K : ℝ) * (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            ∑ k ∈ Finset.range K,
              ∑ j ∈ Finset.Ico (k - k % Q) k,
                ∫ omega, activeDisplacementIntegrand attempt j omega ∂P := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, Finset.mul_sum]
      ring
    _ ≤ (K : ℝ) * (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
          (oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ) *
            ((Q : ℝ) * ∑ k ∈ Finset.range K,
              ∫ omega, activeDisplacementIntegrand attempt k omega ∂P) :=
      add_le_add_right
        (mul_le_mul_of_nonneg_left hblockCount hvarianceCoefficient) _
    _ = (K : ℝ) * (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
          ((Q : ℝ) * ((oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ))) *
            ∑ k ∈ Finset.range K,
              ∫ omega, activeDisplacementIntegrand attempt k omega ∂P := by
      ring
    _ ≤ (K : ℝ) * (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
          ((Q : ℝ) * ((oracle.meanSquareLipschitz : ℝ) ^ 2 / (b : ℝ))) *
            (displacementFactor h params.delta ^ 2 *
              stoppedBaseStepEnergy attempt) :=
      add_le_add_right
        (mul_le_mul_of_nonneg_left hdisplacement hblockCoefficient) _
    _ = (K : ℝ) * (oracle.noiseLevel : ℝ) ^ 2 / (B : ℝ) +
          ((Q : ℝ) * (oracle.meanSquareLipschitz : ℝ) ^ 2 *
              displacementFactor h params.delta ^ 2 / (b : ℝ)) *
            stoppedBaseStepEnergy attempt := by
      ring

end StoppedAttemptAnalysis

end LALM.Correction

end

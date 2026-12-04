module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.CanonicalAttempt
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedEnergy
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionStoppedEnergy
import Mathlib.MeasureTheory.Integral.Bochner.Set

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

namespace CanonicalStoppedAttempt

variable {Q B b : ℕ+} {confidence : ℝ}

/-! The finite canonical recursion agrees with the
    localized state of an arbitrary corrected stochastic run when the two
    runs use the same sample array.  The hypothesis is deliberately explicit:
    constructing a globally measurable corrected tail is a separate concern
    from the finite stopped analysis. -/

/-- A canonical finite stopped state agrees with the
localized state of any corrected stochastic run driven by the same samples. -/
theorem state_eq_localized_of_run
    (run : LALM.Correction.StochasticRun h oracle
      (canonicalProductMeasure ν) x₀ multiplier₀ params Q B b)
    (h_sample : ∀ t i (ω : CanonicalSampleSpace Ξ),
      run.sample t i ω = CanonicalRun.sample t i ω)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : LALM.Correction.StochasticRun.Localization.RegionCondition
      h oracle params confidence X) (K : ℕ)
    (k : Fin (K + 1)) (ω : CanonicalSampleSpace Ξ) :
    (CanonicalStoppedAttempt.attempt (Q := Q) (B := B) (b := b)
      X hX initial_mem h_region K).state k ω =
      StochasticRun.Localization.localizedPreBatchState run X initial_mem
        h_region k.1 ω := by
  rw [CanonicalStoppedAttempt.attempt_state]
  rw [CanonicalStoppedAttempt.state_eq_canonicalLocalizedPreBatchState]
  have hlocalized :=
    StochasticRun.Localization.canonicalLocalizedPreBatchState_apply_samples
      run X initial_mem h_region k.1 ω
  simpa only [h_sample] using hlocalized

end CanonicalStoppedAttempt

namespace StoppedAttempt

variable {K : ℕ}

/-! The finite stopped attempt realizes the canonical recursion of an
    arbitrary corrected scheduled run.  Its sample measurability hypothesis
    is explicit because `StochasticRun` stores only a.e. measurability. -/

/-- A scheduled corrected run admits a finite stopped
attempt whose state is the canonical localized sample-history recursion. -/
theorem exists_ofScheduledRun
    (run : SPIDER.Correction.ScheduledRun h oracle P x₀ multiplier₀ params K)
    (confidence : ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX : MeasurableSet X) (initial_mem : x₀ ∈ X)
    (h_region : StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (h_sample_meas : ∀ k i, Measurable (run.sample k i)) :
    ∃ attempt : SPIDER.Correction.StoppedScheduledAttempt h oracle P
        x₀ multiplier₀ params confidence K X,
      attempt.sample = run.sample ∧
      ∀ (k : Fin (K + 1)) (omega : Ω),
        attempt.state k omega =
          StochasticRun.Localization.canonicalLocalizedPreBatchState h oracle
            params (SPIDER.refreshPeriod K) (SPIDER.refreshBatchSize K)
            (SPIDER.Correction.innerBatchSize h oracle params K) X initial_mem
            h_region k.1 (fun t i ↦ run.sample t.1 i omega) := by
  let stateFn : Fin (K + 1) → Ω →
      StochasticRun.Localization.LocalizedPreBatchState h params X :=
    fun k omega ↦
      StochasticRun.Localization.canonicalLocalizedPreBatchState h oracle params
        (SPIDER.refreshPeriod K) (SPIDER.refreshBatchSize K)
        (SPIDER.Correction.innerBatchSize h oracle params K) X initial_mem
        h_region k.1 (fun t i ↦ run.sample t.1 i omega)
  have hhistory (k : Fin (K + 1)) : Measurable
      (fun omega : Ω ↦ fun t : Fin k.1 ↦ fun i : ℕ ↦ run.sample t.1 i omega) := by
    apply measurable_pi_lambda
    intro t
    apply measurable_pi_lambda
    intro i
    exact h_sample_meas t.1 i
  have hstate_meas (k : Fin (K + 1)) : Measurable (stateFn k) := by
    dsimp [stateFn]
    exact (StochasticRun.Localization.measurable_canonicalLocalizedPreBatchState
      X hX initial_mem h_region k.1).comp (hhistory k)
  have hstate_eq_localized (k : Fin (K + 1)) (omega : Ω) :
      stateFn k omega =
        StochasticRun.Localization.localizedPreBatchState run X initial_mem
          h_region k.1 omega := by
    dsimp [stateFn]
    exact StochasticRun.Localization.canonicalLocalizedPreBatchState_apply_samples
      run X initial_mem h_region k.1 omega
  have hindependent_state (k : Fin K) :
      ProbabilityTheory.IndepFun (stateFn k.castSucc)
        (fun omega i ↦ run.sample k i omega) P := by
    have hindependent :=
      StochasticRun.Localization.indepFun_localizedPreBatchState_freshBatch
        run X hX initial_mem h_region k.1
    have hstate_ae : stateFn k.castSucc =ᵐ[P]
        StochasticRun.Localization.localizedPreBatchState run X initial_mem
          h_region k.1 :=
      Filter.Eventually.of_forall fun omega ↦ hstate_eq_localized k.castSucc omega
    exact hindependent.congr hstate_ae.symm
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hstate_zero (omega : Ω) :
      stateFn ⟨0, Nat.zero_lt_succ K⟩ omega =
        Sum.inr (StochasticRun.Localization.initialActivePreBatchState
          initial_mem h_region) := by
    dsimp [stateFn]
    rw [StochasticRun.Localization.canonicalLocalizedPreBatchState_zero]
  have hstate_succ (k : Fin K) (omega : Ω) :
      stateFn k.succ omega =
        StochasticRun.Localization.canonicalLocalizedTransition h oracle params
          (SPIDER.refreshPeriod K) (SPIDER.refreshBatchSize K)
          (SPIDER.Correction.innerBatchSize h oracle params K) X h_region k.1
          (stateFn k.castSucc omega, fun i ↦ run.sample k i omega) := by
    dsimp [stateFn]
    rw [StochasticRun.Localization.canonicalLocalizedPreBatchState_succ]
    rfl
  refine ⟨{
    measurableSet_localization := hX
    initial_mem := initial_mem
    region_condition := h_region
    sample := run.sample
    measurable_sample := h_sample_meas
    hasLaw_sample := run.hasLaw_sample
    independent_sample := run.independent_sample
    state := stateFn
    measurable_state := hstate_meas
    independent_state_sample := hindependent_state
    state_zero := hstate_zero
    state_succ := hstate_succ }, rfl, ?_⟩
  intro k omega
  rfl

/-- The finite stopped attempt canonically induced by
a scheduled run. -/
noncomputable def ofScheduledRun
    (run : SPIDER.Correction.ScheduledRun h oracle P x₀ multiplier₀ params K)
    (confidence : ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX : MeasurableSet X) (initial_mem : x₀ ∈ X)
    (h_region : StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (h_sample_meas : ∀ k i, Measurable (run.sample k i)) :
    SPIDER.Correction.StoppedScheduledAttempt h oracle P x₀ multiplier₀ params
      confidence K X :=
  Classical.choose
    (exists_ofScheduledRun run confidence X hX initial_mem h_region
      h_sample_meas)

/-- The induced stopped attempt has the canonical
finite state at every index and sample point. -/
theorem ofScheduledRun_state_eq_canonical
    (run : SPIDER.Correction.ScheduledRun h oracle P x₀ multiplier₀ params K)
    (confidence : ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX : MeasurableSet X) (initial_mem : x₀ ∈ X)
    (h_region : StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (h_sample_meas : ∀ k i, Measurable (run.sample k i))
    (k : Fin (K + 1)) (omega : Ω) :
    (ofScheduledRun run confidence X hX initial_mem h_region
      h_sample_meas).state k omega =
      StochasticRun.Localization.canonicalLocalizedPreBatchState h oracle
        params (SPIDER.refreshPeriod K) (SPIDER.refreshBatchSize K)
        (SPIDER.Correction.innerBatchSize h oracle params K) X initial_mem
        h_region k.1 (fun t i ↦ run.sample t.1 i omega) := by
  exact (Classical.choose_spec
    (exists_ofScheduledRun run confidence X hX initial_mem h_region
      h_sample_meas)).2 k omega

/-- The induced finite stopped attempt uses exactly
the sample field of the scheduled run. -/
theorem ofScheduledRun_sample
    (run : SPIDER.Correction.ScheduledRun h oracle P x₀ multiplier₀ params K)
    (confidence : ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX : MeasurableSet X) (initial_mem : x₀ ∈ X)
    (h_region : StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (h_sample_meas : ∀ k i, Measurable (run.sample k i)) :
    (ofScheduledRun run confidence X hX initial_mem h_region
      h_sample_meas).sample = run.sample := by
  exact (Classical.choose_spec
    (exists_ofScheduledRun run confidence X hX initial_mem h_region
      h_sample_meas)).1

/-- The induced stopped state agrees pointwise with
the run's survival-adapted localized state. -/
theorem ofScheduledRun_state_eq_localized
    (run : SPIDER.Correction.ScheduledRun h oracle P x₀ multiplier₀ params K)
    (confidence : ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX : MeasurableSet X) (initial_mem : x₀ ∈ X)
    (h_region : StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (h_sample_meas : ∀ k i, Measurable (run.sample k i))
    (k : Fin (K + 1)) (omega : Ω) :
    (ofScheduledRun run confidence X hX initial_mem h_region
      h_sample_meas).state k omega =
      StochasticRun.Localization.localizedPreBatchState run X initial_mem
        h_region k.1 omega := by
  rw [ofScheduledRun_state_eq_canonical]
  exact StochasticRun.Localization.canonicalLocalizedPreBatchState_apply_samples
    run X initial_mem h_region k.1 omega

/-- Activity of the induced stopped attempt at an
in-horizon index is equivalent to survival of the corrected run to that index. -/
theorem ofScheduledRun_activeAt_iff_survival
    (run : SPIDER.Correction.ScheduledRun h oracle P x₀ multiplier₀ params K)
    (confidence : ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX : MeasurableSet X) (initial_mem : x₀ ∈ X)
    (h_region : StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (h_sample_meas : ∀ k i, Measurable (run.sample k i))
    (k : ℕ) (hk : k ≤ K) (omega : Ω) :
    StoppedAttempt.activeAt
        (ofScheduledRun run confidence X hX initial_mem h_region
          h_sample_meas) k omega ↔
      omega ∈ StochasticRun.Localization.survivalEvent run X k := by
  classical
  let attempt := ofScheduledRun run confidence X hX initial_mem h_region
    h_sample_meas
  constructor
  · intro hactive
    by_contra hsurvival
    obtain ⟨a, ha⟩ :=
      (StoppedAttempt.activeAt_iff_state attempt k omega hk).mp hactive
    have hstate := ofScheduledRun_state_eq_localized run confidence X hX
      initial_mem h_region h_sample_meas ⟨k, Nat.lt_succ_iff.mpr hk⟩ omega
    have hlocal := StochasticRun.Localization.localizedPreBatchState_of_not_mem
      run X initial_mem h_region k omega hsurvival
    rw [hstate, hlocal] at ha
    cases ha
  · intro hsurvival
    apply (StoppedAttempt.activeAt_iff_state attempt k omega hk).mpr
    refine ⟨StochasticRun.Localization.actualActivePreBatchState run X initial_mem
      h_region k omega hsurvival, ?_⟩
    calc
      attempt.state ⟨k, Nat.lt_succ_iff.mpr hk⟩ omega =
          StochasticRun.Localization.localizedPreBatchState run X initial_mem
            h_region k omega :=
        ofScheduledRun_state_eq_localized run confidence X hX initial_mem
          h_region h_sample_meas ⟨k, Nat.lt_succ_iff.mpr hk⟩ omega
      _ = Sum.inr (StochasticRun.Localization.actualActivePreBatchState run X
          initial_mem h_region k omega hsurvival) :=
        StochasticRun.Localization.localizedPreBatchState_of_mem run X
          initial_mem h_region k omega hsurvival

/-! The survival comparisons identify the finite stopped observables in the
    normal form used by the full corrected-run estimates. -/

/-- The finite success event of the induced stopped
attempt is exactly the corrected run's survival event at the horizon. -/
theorem ofScheduledRun_successEvent_eq_survivalEvent
    (run : SPIDER.Correction.ScheduledRun h oracle P x₀ multiplier₀ params K)
    (confidence : ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX : MeasurableSet X) (initial_mem : x₀ ∈ X)
    (h_region : StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (h_sample_meas : ∀ k i, Measurable (run.sample k i)) :
    StoppedAttemptAnalysis.successEvent
        (ofScheduledRun run confidence X hX initial_mem h_region
          h_sample_meas) =
      StochasticRun.Localization.survivalEvent run X K := by
  classical
  let attempt := ofScheduledRun run confidence X hX initial_mem h_region
    h_sample_meas
  ext omega
  rw [StoppedAttemptAnalysis.successEvent_eq_stoppedAttempt]
  constructor
  · intro hsuccess
    have hactive :=
      (StoppedAttempt.mem_successEvent_iff_all_active attempt omega).mp hsuccess
        K (le_refl K)
    exact (ofScheduledRun_activeAt_iff_survival run confidence X hX
      initial_mem h_region h_sample_meas K (le_refl K) omega).mp hactive
  · intro hsurvival
    apply (StoppedAttempt.mem_successEvent_iff_all_active attempt omega).mpr
    intro j hj
    have hsurvival_j : omega ∈ StochasticRun.Localization.survivalEvent run X j :=
      (StochasticRun.Localization.survivalEvent_antitone run X hj) hsurvival
    exact (ofScheduledRun_activeAt_iff_survival run confidence X hX
      initial_mem h_region h_sample_meas j hj omega).mpr hsurvival_j

/-- On terminal survival, every in-horizon primal
coordinate of the induced stopped attempt equals the corrected run coordinate. -/
theorem ofScheduledRun_point_eq_run_of_terminalSurvival
    (run : SPIDER.Correction.ScheduledRun h oracle P x₀ multiplier₀ params K)
    (confidence : ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX : MeasurableSet X) (initial_mem : x₀ ∈ X)
    (h_region : StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (h_sample_meas : ∀ k i, Measurable (run.sample k i))
    (k : ℕ) (hk : k ≤ K) (omega : Ω)
    (hterminal : omega ∈
      StochasticRun.Localization.survivalEvent run X K) :
    StoppedAttempt.point
        (ofScheduledRun run confidence X hX initial_mem h_region
          h_sample_meas) k omega = run.point k omega := by
  let attempt := ofScheduledRun run confidence X hX initial_mem h_region
    h_sample_meas
  have hsurvival : omega ∈
      StochasticRun.Localization.survivalEvent run X k :=
    (StochasticRun.Localization.survivalEvent_antitone run X hk) hterminal
  let actual := StochasticRun.Localization.actualActivePreBatchState run X
    initial_mem h_region k omega hsurvival
  have hstate := ofScheduledRun_state_eq_localized run confidence X hX
    initial_mem h_region h_sample_meas
      ⟨k, Nat.lt_succ_iff.mpr hk⟩ omega
  have hlocal := StochasticRun.Localization.localizedPreBatchState_of_mem
    run X initial_mem h_region k omega hsurvival
  have hactive : attempt.state ⟨k, Nat.lt_succ_iff.mpr hk⟩ omega =
      Sum.inr actual := by
    exact hstate.trans hlocal
  have hcoordinate := StoppedAttempt.activeState_current_eq_point attempt k
    omega hk actual hactive
  calc
    StoppedAttempt.point attempt k omega = actual.1.1 := hcoordinate.symm
    _ = (StochasticRun.Localization.actualPreBatchData run k omega).1 := by
      rw [StochasticRun.Localization.actualActivePreBatchState_coe]
    _ = run.point k omega :=
      StochasticRun.Localization.actualPreBatchData_current run k omega

/-- On terminal survival, every in-horizon multiplier
coordinate of the induced stopped attempt equals the corrected run coordinate. -/
theorem ofScheduledRun_multiplier_eq_run_of_terminalSurvival
    (run : SPIDER.Correction.ScheduledRun h oracle P x₀ multiplier₀ params K)
    (confidence : ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX : MeasurableSet X) (initial_mem : x₀ ∈ X)
    (h_region : StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (h_sample_meas : ∀ k i, Measurable (run.sample k i))
    (k : ℕ) (hk : k ≤ K) (omega : Ω)
    (hterminal : omega ∈
      StochasticRun.Localization.survivalEvent run X K) :
    StoppedAttempt.multiplier
        (ofScheduledRun run confidence X hX initial_mem h_region
          h_sample_meas) k omega = run.multiplier k omega := by
  let attempt := ofScheduledRun run confidence X hX initial_mem h_region
    h_sample_meas
  have hsurvival : omega ∈
      StochasticRun.Localization.survivalEvent run X k :=
    (StochasticRun.Localization.survivalEvent_antitone run X hk) hterminal
  let actual := StochasticRun.Localization.actualActivePreBatchState run X
    initial_mem h_region k omega hsurvival
  have hstate := ofScheduledRun_state_eq_localized run confidence X hX
    initial_mem h_region h_sample_meas
      ⟨k, Nat.lt_succ_iff.mpr hk⟩ omega
  have hlocal := StochasticRun.Localization.localizedPreBatchState_of_mem
    run X initial_mem h_region k omega hsurvival
  have hactive : attempt.state ⟨k, Nat.lt_succ_iff.mpr hk⟩ omega =
      Sum.inr actual := by
    exact hstate.trans hlocal
  have hcoordinate := StoppedAttempt.activeState_multiplier_eq_multiplier
    attempt k omega hk actual hactive
  calc
    StoppedAttempt.multiplier attempt k omega = actual.1.2.2.1 :=
      hcoordinate.symm
    _ = (StochasticRun.Localization.actualPreBatchData run k omega).2.2.1 := by
      rw [StochasticRun.Localization.actualActivePreBatchState_coe]
    _ = run.multiplier k omega :=
      StochasticRun.Localization.actualPreBatchData_multiplier run k omega

/-- On a surviving prefix, the induced stopped base
step is the corrected run's base step. -/
theorem ofScheduledRun_baseStep_eq_run_of_survival
    (run : SPIDER.Correction.ScheduledRun h oracle P x₀ multiplier₀ params K)
    (confidence : ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX : MeasurableSet X) (initial_mem : x₀ ∈ X)
    (h_region : StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (h_sample_meas : ∀ k i, Measurable (run.sample k i))
    (k : ℕ) (hk : k < K) (omega : Ω)
    (hsurvival : omega ∈ StochasticRun.Localization.survivalEvent run X k) :
    StoppedAttempt.baseStep
        (ofScheduledRun run confidence X hX initial_mem h_region
          h_sample_meas) k omega = run.baseStep k omega := by
  let attempt := ofScheduledRun run confidence X hX initial_mem h_region
    h_sample_meas
  have hstate := ofScheduledRun_state_eq_localized run confidence X hX
    initial_mem h_region h_sample_meas
    ⟨k, Nat.lt_succ_of_lt hk⟩ omega
  have hlocal := StochasticRun.Localization.localizedPreBatchState_of_mem
    run X initial_mem h_region k omega hsurvival
  have hactive : attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega =
      Sum.inr (StochasticRun.Localization.actualActivePreBatchState run X
        initial_mem h_region k omega hsurvival) :=
    hstate.trans hlocal
  rw [StoppedAttempt.activeState_baseStep_eq_baseStep attempt k omega hk
    (StochasticRun.Localization.actualActivePreBatchState run X initial_mem
      h_region k omega hsurvival) hactive]
  have hsample : attempt.sample = run.sample := by
    simpa only [attempt] using
      ofScheduledRun_sample run confidence X hX initial_mem h_region
        h_sample_meas
  have hbatch : attempt.batch k omega = fun i ↦ run.sample k i omega := by
    funext i
    exact congrFun (congrFun (congrFun hsample k) i) omega
  rw [hbatch]
  exact StochasticRun.Localization.canonicalActiveBaseStepAt_actual run X
    initial_mem h_region k omega hsurvival

/-- After a stopped prefix exits, its padded base
step is zero. -/
theorem ofScheduledRun_baseStep_eq_zero_of_not_survival
    (run : SPIDER.Correction.ScheduledRun h oracle P x₀ multiplier₀ params K)
    (confidence : ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX : MeasurableSet X) (initial_mem : x₀ ∈ X)
    (h_region : StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (h_sample_meas : ∀ k i, Measurable (run.sample k i))
    (k : ℕ) (hk : k < K) (omega : Ω)
    (hsurvival : omega ∉ StochasticRun.Localization.survivalEvent run X k) :
    StoppedAttempt.baseStep
        (ofScheduledRun run confidence X hX initial_mem h_region
          h_sample_meas) k omega = 0 := by
  let attempt := ofScheduledRun run confidence X hX initial_mem h_region
    h_sample_meas
  change StoppedAttempt.baseStep attempt k omega = 0
  have hstate := ofScheduledRun_state_eq_localized run confidence X hX
    initial_mem h_region h_sample_meas
    ⟨k, Nat.lt_succ_of_lt hk⟩ omega
  have hlocal := StochasticRun.Localization.localizedPreBatchState_of_not_mem
    run X initial_mem h_region k omega hsurvival
  have hstate' : attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega =
      StochasticRun.Localization.localizedPreBatchState run X initial_mem
        h_region k omega := by
    simpa only [attempt] using hstate
  rw [StoppedAttempt.baseStep, dif_pos hk, hstate', hlocal]
  rfl

/-- The finite stopped base-step integrand is the
survival indicator of the corresponding full-run square. -/
theorem ofScheduledRun_activeBaseStepIntegrand_eq_indicator
    (run : SPIDER.Correction.ScheduledRun h oracle P x₀ multiplier₀ params K)
    (confidence : ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX : MeasurableSet X) (initial_mem : x₀ ∈ X)
    (h_region : StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (h_sample_meas : ∀ k i, Measurable (run.sample k i))
    (k : ℕ) (hk : k < K) (omega : Ω) :
    StoppedAttemptAnalysis.activeBaseStepIntegrand
        (ofScheduledRun run confidence X hX initial_mem h_region
          h_sample_meas) k omega =
      (StochasticRun.Localization.survivalEvent run X k).indicator
        (fun ω ↦ ‖run.baseStep k ω‖ ^ 2) omega := by
  by_cases hsurvival : omega ∈
      StochasticRun.Localization.survivalEvent run X k
  · rw [StoppedAttemptAnalysis.activeBaseStepIntegrand, dif_pos hk,
      ofScheduledRun_baseStep_eq_run_of_survival run confidence X hX
        initial_mem h_region h_sample_meas k hk omega hsurvival,
      Set.indicator_of_mem hsurvival]
  · rw [StoppedAttemptAnalysis.activeBaseStepIntegrand, dif_pos hk,
      ofScheduledRun_baseStep_eq_zero_of_not_survival run confidence X
        hX initial_mem h_region h_sample_meas k hk omega hsurvival,
      Set.indicator_of_notMem hsurvival]
    simp

/-- The finite stopped gradient-error integrand is
the survival indicator of the corrected run's clipped estimator error. -/
theorem ofScheduledRun_activeGradientErrorIntegrand_eq_indicator
    (run : SPIDER.Correction.ScheduledRun h oracle P x₀ multiplier₀ params K)
    (confidence : ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX : MeasurableSet X) (initial_mem : x₀ ∈ X)
    (h_region : StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (h_sample_meas : ∀ k i, Measurable (run.sample k i))
    (k : ℕ) (hk : k < K) (omega : Ω) :
    StoppedAttemptAnalysis.activeGradientErrorIntegrand
        (ofScheduledRun run confidence X hX initial_mem h_region
          h_sample_meas) k omega =
      (StochasticRun.Localization.survivalEvent run X k).indicator
        (fun ω ↦ ‖run.gradientError k ω‖ ^ 2) omega := by
  let attempt := ofScheduledRun run confidence X hX initial_mem h_region
    h_sample_meas
  by_cases hsurvival : omega ∈
      StochasticRun.Localization.survivalEvent run X k
  · have hstate := ofScheduledRun_state_eq_localized run confidence X hX
      initial_mem h_region h_sample_meas
      ⟨k, Nat.lt_succ_of_lt hk⟩ omega
    have hlocal := StochasticRun.Localization.localizedPreBatchState_of_mem
      run X initial_mem h_region k omega hsurvival
    have hactive : attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega =
        Sum.inr (StochasticRun.Localization.actualActivePreBatchState run X
          initial_mem h_region k omega hsurvival) :=
      hstate.trans hlocal
    have hsample : attempt.sample = run.sample := by
      simpa only [attempt] using
        ofScheduledRun_sample run confidence X hX initial_mem h_region
          h_sample_meas
    have hbatch : attempt.batch k omega = fun i ↦ run.sample k i omega := by
      funext i
      exact congrFun (congrFun (congrFun hsample k) i) omega
    rw [StoppedAttemptAnalysis.activeGradientErrorIntegrand_eq_canonical
      attempt k omega hk
      (StochasticRun.Localization.actualActivePreBatchState run X initial_mem
        h_region k omega hsurvival) hactive,
      hbatch, StochasticRun.Localization.actualActivePreBatchState_coe,
      StochasticRun.Localization.canonicalRawEstimateAt_apply_samples,
      StochasticRun.Localization.actualPreBatchData_current,
      Set.indicator_of_mem hsurvival, run.gradientError_apply,
      run.gradientEstimate_apply, SPIDER.estimate_apply]
  · have hstate := ofScheduledRun_state_eq_localized run confidence X hX
      initial_mem h_region h_sample_meas
      ⟨k, Nat.lt_succ_of_lt hk⟩ omega
    have hlocal := StochasticRun.Localization.localizedPreBatchState_of_not_mem
      run X initial_mem h_region k omega hsurvival
    have hstate' : attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega =
        Sum.inl () := by
      exact hstate.trans hlocal
    rw [StoppedAttemptAnalysis.activeGradientErrorIntegrand, dif_pos hk,
      hstate', Set.indicator_of_notMem hsurvival]
    rfl

/-- The two analytic energies of the induced finite
stopped attempt equal the corresponding survival-restricted run energies. -/
theorem ofScheduledRun_stoppedEnergies_eq
    (run : SPIDER.Correction.ScheduledRun h oracle P x₀ multiplier₀ params K)
    (confidence : ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX : MeasurableSet X) (initial_mem : x₀ ∈ X)
    (h_region : StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (h_sample_meas : ∀ k i, Measurable (run.sample k i)) :
    StoppedAttemptAnalysis.stoppedGradientErrorEnergy
        (ofScheduledRun run confidence X hX initial_mem h_region
          h_sample_meas) =
        StochasticRun.Localization.stoppedGradientErrorEnergy run X K ∧
      StoppedAttemptAnalysis.stoppedBaseStepEnergy
        (ofScheduledRun run confidence X hX initial_mem h_region
          h_sample_meas) =
        StochasticRun.Localization.stoppedBaseStepEnergy run X K := by
  constructor
  · rw [StoppedAttemptAnalysis.stoppedGradientErrorEnergy,
      StochasticRun.Localization.stoppedGradientErrorEnergy_def]
    apply Finset.sum_congr rfl
    intro k hk
    have hklt : k < K := Finset.mem_range.mp hk
    rw [← integral_indicator₀
      (StochasticRun.Localization.nullMeasurableSet_survivalEvent run X hX k)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun omega ↦
      ofScheduledRun_activeGradientErrorIntegrand_eq_indicator run
        confidence X hX initial_mem h_region h_sample_meas k hklt omega)
  · rw [StoppedAttemptAnalysis.stoppedBaseStepEnergy,
      StochasticRun.Localization.stoppedBaseStepEnergy_def]
    apply Finset.sum_congr rfl
    intro k hk
    have hklt : k < K := Finset.mem_range.mp hk
    rw [← integral_indicator₀
      (StochasticRun.Localization.nullMeasurableSet_survivalEvent run X hX k)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun omega ↦
      ofScheduledRun_activeBaseStepIntegrand_eq_indicator run confidence
        X hX initial_mem h_region h_sample_meas k hklt omega)

end StoppedAttempt

end LALM.Correction

end

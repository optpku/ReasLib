/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedSemantics
import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.BaseStep
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Bounds on the active prefix of a stopped LALM attempt

The finite stopped-prefix invariant bounds the model steps and the multipliers
through the last executed transition, including the first exit endpoint when
there is one. The clipped stochastic recursion and the localization buffer
establish this invariant for the canonical prefix. The multiplier update then
bounds the constraint violation at the first exit endpoint.
-/

public section

open MeasureTheory
open scoped NNReal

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
variable {Q B b : ℕ+} {confidence : ℝ} {K : ℕ}
variable {X : Set (EuclideanSpace ℝ (Fin n))}

/-- The finite base-prefix invariant bounds the model-step norm on each charged
transition and the multiplier norm through the last charged endpoint of a fixed
absorbing stopped attempt. -/
structure FiniteStoppedPrefixInvariant
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    : Prop where
  /-- Every charged transition before the first exit has the prescribed step
  radius. -/
  step_bound :
    ∀ (omega : Ω) (k : Fin K),
      k.1 < canonicalPrefixLength attempt omega →
      ‖attempt.baseStep k omega‖ ≤ params.delta
  /-- Every state through the charged prefix, including a first outside
  endpoint, satisfies the prescribed multiplier bound. -/
  multiplier_bound :
    ∀ (omega : Ω) (k : Fin (K + 1)),
      k.1 ≤ canonicalPrefixLength attempt omega →
      ‖attempt.multiplier k omega‖ ≤ params.multiplierBound

/-- An active-step norm bound and a multiplier bound through the final charged
endpoint give the finite stopped prefix invariant. -/
theorem FiniteStoppedPrefixInvariant.ofActiveStepBound
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (step_bound : ∀ (omega : Ω) (k : Fin K),
      attempt.activeAt k.castSucc omega → ‖attempt.baseStep k omega‖ ≤ params.delta)
    (multiplier_bound : ∀ (omega : Ω) (k : Fin (K + 1)),
      k.1 ≤ canonicalPrefixLength attempt omega →
      ‖attempt.multiplier k omega‖ ≤ params.multiplierBound) :
    FiniteStoppedPrefixInvariant attempt :=
  { step_bound := fun omega k hk ↦
      step_bound omega k
        ((activeAt_iff_lt_canonicalPrefixLength attempt omega k.val k.isLt).mpr hk)
    multiplier_bound := multiplier_bound }

/-- Certify the supplied stopped attempt using a norm bound on every active
base step and a multiplier bound through the final charged endpoint, inclusive. -/
def FiniteStoppedPrefixInvariant.certifyOfActiveStepBound
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (step_bound : ∀ (omega : Ω) (k : Fin K),
      attempt.activeAt k.castSucc omega → ‖attempt.baseStep k omega‖ ≤ params.delta)
    (multiplier_bound : ∀ (omega : Ω) (k : Fin (K + 1)),
      k.1 ≤ canonicalPrefixLength attempt omega →
      ‖attempt.multiplier k omega‖ ≤ params.multiplierBound) :
    {a : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X //
      FiniteStoppedPrefixInvariant a} :=
  ⟨attempt, FiniteStoppedPrefixInvariant.ofActiveStepBound attempt step_bound multiplier_bound⟩

/-- The localization buffer puts the computed endpoint of a bounded active base
step in the regularity region, including when that endpoint leaves `X`. -/
theorem nextPoint_mem_region_of_active_of_norm_baseStep_le
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin K) (omega : Ω)
    (hactive : attempt.activeAt k.castSucc omega)
    (hstep : ‖attempt.baseStep k omega‖ ≤ params.delta) :
    nextPointAt h oracle params Q B b k.1
        (attempt.state k.castSucc omega, attempt.batch k.1 omega) ∈ h.region := by
  have hx : attempt.point k.castSucc omega ∈ X :=
    StoppedAttemptAnalysis.point_mem_of_active attempt k.castSucc omega
      hactive
  have hmodelStep :=
    StoppedAttempt.baseStep_eq_activeModelStep attempt k omega hactive
  apply nextPointAt_mem_region_of_mem_of_norm_baseStep_le
    h oracle params Q B b
    confidence X attempt.region_condition k.1
    (attempt.state k.castSucc omega, attempt.batch k.1 omega) hx
  rw [← hmodelStep]
  exact hstep

/-- On an active transition with a bounded base step, the multiplier increment
is the penalty times the original constraint map at the stored successor. -/
theorem multiplier_succ_eq_actual_of_active_of_step_bound
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin K) (omega : Ω)
    (hactive : attempt.activeAt k.castSucc omega)
    (hstep : ‖attempt.baseStep k omega‖ ≤ params.delta) :
    attempt.multiplier k.succ omega =
      attempt.multiplier k.castSucc omega +
        (params.rho : ℝ) • c (attempt.point k.succ omega) := by
  have hnextRegion :=
    nextPoint_mem_region_of_active_of_norm_baseStep_le attempt k omega hactive hstep
  have hmultiplier :=
    StoppedAttempt.multiplier_succ_of_active attempt k omega hactive
  have hactual :=
    nextMultiplierAt_eq_actual_of_nextPoint_mem_region
      h oracle params Q B b
      k.1 (attempt.state k.castSucc omega, attempt.batch k.1 omega) hnextRegion
  have hpoint := StoppedAttempt.point_succ_of_active attempt k omega hactive
  rw [hmultiplier]
  simpa only [hpoint, StoppedAttempt.multiplier] using hactual

/-- The step component of a finite stopped prefix invariant certifies local
regularity for every endpoint that is actually charged. -/
theorem endpoint_mem_region_of_prefix_invariant
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (invariant : FiniteStoppedPrefixInvariant attempt)
    (omega : Ω) (k : Fin K)
    (hk : k.1 < canonicalPrefixLength attempt omega) :
    nextPointAt h oracle params Q B b k.1
        (attempt.state k.castSucc omega, attempt.batch k.1 omega) ∈ h.region := by
  have hactive : attempt.activeAt k.castSucc omega :=
    (activeAt_iff_lt_canonicalPrefixLength attempt omega k.1 k.isLt).mpr hk
  exact nextPoint_mem_region_of_active_of_norm_baseStep_le attempt k omega hactive
    (invariant.step_bound omega k hk)

/-- Under the prefix invariant, every charged multiplier update uses the
original constraint map at the stored successor, including the first endpoint
outside `X`. -/
theorem multiplier_succ_eq_actual_of_prefix_invariant
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (invariant : FiniteStoppedPrefixInvariant attempt)
    (omega : Ω) (k : Fin K)
    (hk : k.1 < canonicalPrefixLength attempt omega) :
    attempt.multiplier k.succ omega =
      attempt.multiplier k.castSucc omega +
        (params.rho : ℝ) • c (attempt.point k.succ omega) := by
  have hactive : attempt.activeAt k.castSucc omega :=
    (activeAt_iff_lt_canonicalPrefixLength attempt omega k.1 k.isLt).mpr hk
  exact multiplier_succ_eq_actual_of_active_of_step_bound attempt k omega hactive
    (invariant.step_bound omega k hk)

/-- At a failed first exit, the multiplier update and the bounds on its two
adjacent multipliers give `ρ ‖c xτ‖ ≤ 2 * Λ` at the retained endpoint `xτ`. -/
theorem firstExitEndpoint_constraint_norm_le
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (invariant : FiniteStoppedPrefixInvariant attempt)
    (omega : Ω) (hfailure : omega ∉ attempt.successEvent) :
    (params.rho : ℝ) *
        ‖c (attempt.point
          (⟨StoppedAttempt.firstExitEndpoint attempt omega,
            Nat.lt_succ_of_le
              ((StoppedAttempt.not_mem_successEvent_iff_firstExitEndpoint_le
                attempt omega).mp hfailure)⟩ : Fin (K + 1)) omega)‖ ≤
      2 * (params.multiplierBound : ℝ) := by
  have hspec := StoppedAttempt.firstExitEndpoint_spec_of_failure attempt omega hfailure
  let tau : ℕ := StoppedAttempt.firstExitEndpoint attempt omega
  have htau_pos : 1 ≤ tau := by
    simpa only [tau] using hspec.1
  have htau_le : tau ≤ K := by
    simpa only [tau] using hspec.2.1
  let k : Fin K := ⟨tau - 1, by omega⟩
  have hlength : canonicalPrefixLength attempt omega = tau := min_eq_right htau_le
  have hkprefix : k.1 < canonicalPrefixLength attempt omega := by
    rw [hlength]
    change tau - 1 < tau
    omega
  have hupdate :=
    multiplier_succ_eq_actual_of_prefix_invariant attempt invariant omega k hkprefix
  have hendpoint :
      k.succ =
        (⟨StoppedAttempt.firstExitEndpoint attempt omega,
          Nat.lt_succ_of_le htau_le⟩ : Fin (K + 1)) := by
    apply Fin.ext
    dsimp [k, tau]
    omega
  have hpreviousBound :
      ‖attempt.multiplier k.castSucc omega‖ ≤ (params.multiplierBound : ℝ) := by
    apply invariant.multiplier_bound omega k.castSucc
    exact hkprefix.le
  have hendpointBound :
      ‖attempt.multiplier k.succ omega‖ ≤ (params.multiplierBound : ℝ) := by
    apply invariant.multiplier_bound omega k.succ
    rw [hlength, hendpoint]
  have hresidualIdentity :
      (params.rho : ℝ) • c (attempt.point k.succ omega) =
        attempt.multiplier k.succ omega - attempt.multiplier k.castSucc omega :=
    eq_sub_of_add_eq' hupdate.symm
  have hrho : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  rw [← hendpoint]
  calc
    (params.rho : ℝ) * ‖c (attempt.point k.succ omega)‖ =
        ‖(params.rho : ℝ) • c (attempt.point k.succ omega)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrho]
    _ = ‖attempt.multiplier k.succ omega -
          attempt.multiplier k.castSucc omega‖ :=
      congrArg norm hresidualIdentity
    _ ≤ ‖attempt.multiplier k.succ omega‖ +
          ‖attempt.multiplier k.castSucc omega‖ := norm_sub_le _ _
    _ ≤ 2 * (params.multiplierBound : ℝ) := by linarith

/-- Under the prefix invariant, every in-horizon base step has norm at most the
step radius. Charged transitions satisfy the invariant and inactive steps vanish. -/
theorem norm_baseStep_le_of_prefixInvariant
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (invariant : FiniteStoppedPrefixInvariant attempt)
    (k : Fin K) (omega : Ω) :
    ‖attempt.baseStep k omega‖ ≤ params.delta := by
  by_cases hactive : attempt.activeAt k.castSucc omega
  · have hkprefix : k.1 < canonicalPrefixLength attempt omega := by
      exact (activeAt_iff_lt_canonicalPrefixLength attempt omega k.1 k.isLt).mp
        hactive
    exact invariant.step_bound omega k hkprefix
  · have hfrozen := StoppedAttempt.frozen_successor_of_inactive
      attempt k omega hactive
    rw [hfrozen.2.2]
    simp

open LALM.FiniteStopped
open scoped InnerProductSpace LALM

/-- Every finite base-step observable is the
displacement in the corresponding point recurrence. -/
theorem point_succ_eq_add_baseStep
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin K) (omega : Ω) :
    attempt.point k.succ omega =
      attempt.point k.castSucc omega + attempt.baseStep k omega := by
  unfold StoppedAttempt.baseStep
  module

/-- An active stopped base step globally minimizes the
explicit-gradient quadratic model at its current state. -/
theorem activeBaseStep_minimizes_model_of_active
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin K) (omega : Ω)
    (hactive : attempt.activeAt k.castSucc omega) :
    IsMinOn
      (LALM.stepModelWithGradient c
        (clippedEstimateAt h oracle Q B b k.1
          (attempt.state k.castSucc omega, attempt.batch k.1 omega))
        params.rho params.beta
        (attempt.point k.castSucc omega)
        (attempt.multiplier k.castSucc omega)) Set.univ
      (attempt.baseStep k omega) := by
  have hpoint : attempt.point k.castSucc omega ∈ h.region :=
    StoppedAttemptAnalysis.point_mem_region_of_active attempt k.castSucc omega
      (by simpa only [Fin.castSucc_mk] using hactive)
  have hcanonical := LALM.Run.modelStep_minimizes c params.rho params.beta
    (attempt.point k.castSucc omega)
    (clippedEstimateAt h oracle Q B b k.1
      (attempt.state k.castSucc omega, attempt.batch k.1 omega))
    (attempt.multiplier k.castSucc omega)
    params.spec.1.2.2.1 params.spec.1.2.1
  have hbase := StoppedAttempt.baseStep_eq_activeModelStep attempt k omega hactive
  rw [hbase]
  have hstepEq :
      baseStepAt h oracle params Q B b k.1
          (attempt.state k.castSucc omega, attempt.batch k.1 omega) =
        LALM.Run.modelStep c params.rho params.beta
          (attempt.point k.castSucc omega)
          (clippedEstimateAt h oracle Q B b k.1
            (attempt.state k.castSucc omega, attempt.batch k.1 omega))
          (attempt.multiplier k.castSucc omega) := by
    unfold baseStepAt
    rw [Function.comp_apply]
    rw [LALM.Run.modelStepExtension_eq h params.rho params.beta]
    · rfl
    simpa only [modelInputAt, StoppedAttempt.point, StoppedAttempt.multiplier]
      using hpoint
  rw [hstepEq]
  exact hcanonical

/-- A point in the localization set and a bounded step
give a whole regularity segment, including a possible exit endpoint. -/
theorem segment_subset_region_of_mem_X_of_step_bound
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (x p : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ X) (hstep : ‖p‖ ≤ params.delta) :
    segment ℝ x (x + p) ⊆ h.region := by
  intro y hy
  apply attempt.region_condition.thickening_subset
  apply Metric.mem_cthickening_of_dist_le y x params.delta X hx
  have hdist : dist x (x + p) ≤ params.delta := by
    rw [dist_eq_norm, norm_sub_rev, add_sub_cancel_left]
    exact hstep
  exact (Metric.mem_closedBall.mp
    (segment_subset_closedBall_left x (x + p) hy)).trans hdist

/-- Earlier finite-prefix bounds control the effective
multiplier appearing in the current base-model normal equation. -/
theorem norm_effectiveMultiplier_le_of_prefix_bounds
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (omega : Ω) (k : Fin K)
    (hkPrefix : k.1 < canonicalPrefixLength attempt omega)
    (hstepBound : ∀ j : Fin K, j.1 < k.1 →
      ‖attempt.baseStep j omega‖ ≤ params.delta)
    (hmultiplierBound : ∀ j : Fin (K + 1), j.1 ≤ k.1 →
      ‖attempt.multiplier j omega‖ ≤ params.multiplierBound) :
    ‖attempt.multiplier k.castSucc omega +
        (params.rho : ℝ) • c (attempt.point k.castSucc omega)‖ ≤
      3 * (params.multiplierBound : ℝ) := by
  by_cases hkZero : k.1 = 0
  · have hindex : k.castSucc =
        (⟨0, Nat.zero_lt_succ K⟩ : Fin (K + 1)) := by
      apply Fin.ext
      exact hkZero
    rw [hindex]
    unfold StoppedAttempt.multiplier StoppedAttempt.point
    rw [attempt.state_zero]
    change ‖multiplier₀ + (params.rho : ℝ) • c x₀‖ ≤
      3 * (params.multiplierBound : ℝ)
    calc
      ‖multiplier₀ + (params.rho : ℝ) • c x₀‖ ≤
          ‖multiplier₀‖ + ‖(params.rho : ℝ) • c x₀‖ := norm_add_le _ _
      _ = ‖multiplier₀‖ + params.rho * ‖c x₀‖ := by
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos params.spec.1.2.2.1]
      _ ≤ 3 * params.multiplierBound := by
        have hboundNonneg : (0 : ℝ) ≤ params.multiplierBound := by positivity
        linarith [params.norm_multiplier₀_le, params.initialResidual_le]
  · let previous : Fin K := ⟨k.1 - 1, by omega⟩
    have hkPos : 1 ≤ k.1 := Nat.one_le_iff_ne_zero.mpr hkZero
    have hpreviousPrefix :
        previous.1 < canonicalPrefixLength attempt omega := by
      dsimp only [previous]
      omega
    have hpreviousActive : attempt.activeAt previous.castSucc omega :=
      (activeAt_iff_lt_canonicalPrefixLength attempt omega previous.1
        previous.isLt).2 hpreviousPrefix
    have hpreviousStep : ‖attempt.baseStep previous omega‖ ≤ params.delta :=
      hstepBound previous (by
        dsimp only [previous]
        omega)
    have hupdate := multiplier_succ_eq_actual_of_active_of_step_bound attempt
      previous omega hpreviousActive hpreviousStep
    have hindex : previous.succ = k.castSucc := by
      apply Fin.ext
      change (k.1 - 1) + 1 = k.1
      omega
    have heffective :
        attempt.multiplier k.castSucc omega +
            (params.rho : ℝ) • c (attempt.point k.castSucc omega) =
          (2 : ℝ) • attempt.multiplier k.castSucc omega -
            attempt.multiplier previous.castSucc omega := by
      rw [← hindex, hupdate]
      module
    rw [heffective]
    calc
      ‖(2 : ℝ) • attempt.multiplier k.castSucc omega -
          attempt.multiplier previous.castSucc omega‖ ≤
          ‖(2 : ℝ) • attempt.multiplier k.castSucc omega‖ +
            ‖attempt.multiplier previous.castSucc omega‖ := norm_sub_le _ _
      _ = 2 * ‖attempt.multiplier k.castSucc omega‖ +
          ‖attempt.multiplier previous.castSucc omega‖ := by
        rw [norm_smul, Real.norm_ofNat]
      _ ≤ 3 * params.multiplierBound := by
        have hcurrent := hmultiplierBound k.castSucc (by exact le_rfl)
        have hprevious := hmultiplierBound previous.castSucc (by
          change k.1 - 1 ≤ k.1
          exact Nat.sub_le _ _)
        have hboundNonneg : (0 : ℝ) ≤ params.multiplierBound := by positivity
        linarith

/-- The clipped stochastic base recursion satisfies the
step and multiplier bounds on every finite stopped prefix. -/
theorem canonicalPrefix_normBounds
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (omega : Ω) (N : ℕ)
    (hN : N ≤ canonicalPrefixLength attempt omega) :
    (∀ k : Fin K, k.1 < N →
      ‖attempt.baseStep k omega‖ ≤ params.delta) ∧
    (∀ k : Fin (K + 1), k.1 ≤ N →
      ‖attempt.multiplier k omega‖ ≤ params.multiplierBound) := by
  induction N with
  | zero =>
      constructor
      · intro k hk
        omega
      · intro k hk
        have hkzero : k.1 = 0 := by omega
        have hindex : k = (⟨0, Nat.zero_lt_succ K⟩ : Fin (K + 1)) := by
          apply Fin.ext
          exact hkzero
        rw [hindex]
        unfold StoppedAttempt.multiplier
        rw [attempt.state_zero]
        exact params.norm_multiplier₀_le
  | succ N ih =>
      have hprefixN : N ≤ canonicalPrefixLength attempt omega := by omega
      have hbounds := ih hprefixN
      have hprefixLe : canonicalPrefixLength attempt omega ≤ K :=
        canonicalPrefixLength_le attempt omega
      have hNK : N < K := by omega
      let k : Fin K := ⟨N, hNK⟩
      have hkPrefix : k.1 < canonicalPrefixLength attempt omega := by
        dsimp only [k]
        omega
      have hactive : attempt.activeAt k.castSucc omega :=
        (activeAt_iff_lt_canonicalPrefixLength attempt omega k.1 k.isLt).2
          hkPrefix
      have hx : attempt.point k.castSucc omega ∈ h.region :=
        point_mem_region_of_active attempt k.castSucc omega hactive
      have hxX : attempt.point k.castSucc omega ∈ X :=
        point_mem_of_active attempt k.castSucc omega hactive
      have hgradient :
          ‖clippedEstimateAt h oracle Q B b k.1
              (attempt.state k.castSucc omega, attempt.batch k.1 omega)‖ ≤
            h.gradientBound := by
        unfold clippedEstimateAt
        exact SPIDER.norm_clip_le h.gradientBound _
      have heffective := norm_effectiveMultiplier_le_of_prefix_bounds attempt
        omega k hkPrefix
        (fun j hj ↦ hbounds.1 j (by
          exact hj))
        (fun j hj ↦ hbounds.2 j (by
          exact hj))
      have hminimizes := activeBaseStep_minimizes_model_of_active attempt
        k omega hactive
      have hnewStep : ‖attempt.baseStep k omega‖ ≤ params.delta :=
        normBaseStep_le_of_minimizes h params
          (attempt.point k.castSucc omega)
          (clippedEstimateAt h oracle Q B b k.1
            (attempt.state k.castSucc omega, attempt.batch k.1 omega))
          (attempt.multiplier k.castSucc omega)
          (attempt.baseStep k omega) hx hgradient heffective hminimizes
      have hsegment := segment_subset_region_of_mem_X_of_step_bound attempt
        (attempt.point k.castSucc omega) (attempt.baseStep k omega) hxX hnewStep
      have hnewMultiplierBase := normBaseNextMultiplier_le_of_minimizes h params
        (attempt.point k.castSucc omega)
        (clippedEstimateAt h oracle Q B b k.1
          (attempt.state k.castSucc omega, attempt.batch k.1 omega))
        (attempt.baseStep k omega)
        (attempt.multiplier k.castSucc omega) hsegment hnewStep hgradient
        hminimizes
      have hupdate := multiplier_succ_eq_actual_of_active_of_step_bound attempt
        k omega hactive hnewStep
      have hpoint := point_succ_eq_add_baseStep attempt k omega
      have hnewMultiplier :
          ‖attempt.multiplier k.succ omega‖ ≤ params.multiplierBound := by
        have hbridge :
            attempt.multiplier k.succ omega =
              baseNextMultiplier c params.rho
                (attempt.point k.castSucc omega)
                (attempt.multiplier k.castSucc omega)
                (attempt.baseStep k omega) := by
          rw [hupdate, baseNextMultiplier_def, ← hpoint]
        rw [hbridge]
        exact hnewMultiplierBase
      constructor
      · intro j hj
        by_cases hjold : j.1 < N
        · exact hbounds.1 j hjold
        · have hjeq : j = k := by
            apply Fin.ext
            dsimp only [k]
            omega
          simpa only [hjeq] using hnewStep
      · intro j hj
        by_cases hjold : j.1 ≤ N
        · exact hbounds.2 j hjold
        · have hjeq : j = k.succ := by
            apply Fin.ext
            change j.1 = N + 1
            omega
          simpa only [hjeq] using hnewMultiplier

/-- Safe parameters, the localization buffer, and clipped
stochastic gradients imply the canonical finite stopped-prefix invariant. -/
theorem finiteStoppedPrefixInvariant
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) :
    FiniteStoppedPrefixInvariant attempt := by
  refine {
    step_bound := ?_
    multiplier_bound := ?_
  }
  · intro omega k hk
    exact (canonicalPrefix_normBounds attempt omega
      (canonicalPrefixLength attempt omega) le_rfl).1 k hk
  · intro omega k hk
    exact (canonicalPrefix_normBounds attempt omega
      (canonicalPrefixLength attempt omega) le_rfl).2 k hk

end LALM.FiniteStopped.StoppedAttemptAnalysis

end

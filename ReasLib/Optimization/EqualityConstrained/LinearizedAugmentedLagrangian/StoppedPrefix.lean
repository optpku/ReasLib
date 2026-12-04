/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedSemantics
import Mathlib.Tactic.Linarith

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

end LALM.FiniteStopped.StoppedAttemptAnalysis

end

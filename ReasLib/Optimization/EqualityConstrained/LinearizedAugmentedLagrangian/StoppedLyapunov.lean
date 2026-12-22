/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedPrefix
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedEnergy
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticLyapunov
import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.TransitionLyapunov
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lyapunov bounds for finite stopped attempts

The stopped potential is the augmented Lagrangian plus a weighted squared
preceding base step. The finite states are extended to natural indices so that
the one-step descent estimate applies on consecutive active transitions.
The active-prefix invariant supplies the segment, step, and multiplier bounds
needed for that estimate.

The module bounds the first and final potential values and compares the
potential with the objective at points with bounded multipliers. Both the
step and estimator-error integrands vanish after the active prefix.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace LALM NNReal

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

open LALM.FiniteStopped

variable {attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X}

/-- The natural-index point observable extends the
finite stopped point by zero beyond the prescribed horizon. -/
@[expose] noncomputable def canonicalPointNat
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (omega : Ω) : EuclideanSpace ℝ (Fin n) :=
  if hk : k ≤ K then
    attempt.point ⟨k, Nat.lt_succ_iff.mpr hk⟩ omega
  else 0

/-- The natural-index multiplier observable extends
the finite stopped multiplier by zero beyond the prescribed horizon. -/
@[expose] noncomputable def canonicalMultiplierNat
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (omega : Ω) : EuclideanSpace ℝ (Fin m) :=
  if hk : k ≤ K then
    attempt.multiplier ⟨k, Nat.lt_succ_iff.mpr hk⟩ omega
  else 0

/-- The preceding stopped base step is zero at
initialization and outside the finite horizon. -/
@[expose] noncomputable def canonicalPreviousStep
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (omega : Ω) : EuclideanSpace ℝ (Fin n) :=
  if _hk : k = 0 then 0
  else if hkK : k - 1 < K then
    attempt.baseStep ⟨k - 1, hkK⟩ omega
  else 0

/-- The finite stopped Lyapunov value is the augmented
Lagrangian plus the scaled preceding-step square. -/
@[expose] noncomputable def finiteActiveLyapunov
    (h : EqualityConstrained.Regularity f c)
    (params : LALM.Parameters h x₀ multiplier₀)
    (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (previousStep : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ℒ[f, c; params.rho](x, multiplier) +
    (LALM.multiplierPrimalConstant h params.delta params.beta params.rho
      params.multiplierBound / params.rho) * ‖previousStep‖ ^ 2

/-- The actual finite stopped Lyapunov sequence is
defined on natural indices using the bounded stopped observables. -/
@[expose] noncomputable def canonicalFiniteLyapunov
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (omega : Ω) : ℝ :=
  finiteActiveLyapunov h params
    (canonicalPointNat attempt k omega)
    (canonicalMultiplierNat attempt k omega)
    (canonicalPreviousStep attempt k omega)

/-- Bounded natural indices reduce the point adapter
to the original finite stopped point. -/
theorem canonicalPointNat_eq_point
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (hk : k ≤ K) (omega : Ω) :
    canonicalPointNat attempt k omega =
      attempt.point ⟨k, Nat.lt_succ_iff.mpr hk⟩ omega := by
  rw [canonicalPointNat, dite_eq_left hk]

/-- Bounded natural indices reduce the multiplier
adapter to the original finite stopped multiplier. -/
theorem canonicalMultiplierNat_eq_multiplier
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (hk : k ≤ K) (omega : Ω) :
    canonicalMultiplierNat attempt k omega =
      attempt.multiplier ⟨k, Nat.lt_succ_iff.mpr hk⟩ omega := by
  rw [canonicalMultiplierNat, dite_eq_left hk]

/-- The natural previous-step adapter at a positive
index is the corresponding finite stopped base step. -/
theorem canonicalPreviousStep_succ_eq_baseStep
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin K) (omega : Ω) :
    canonicalPreviousStep attempt (k.1 + 1) omega =
      attempt.baseStep k omega := by
  unfold canonicalPreviousStep
  rw [dite_eq_right (Nat.succ_ne_zero k.1)]
  have hindex : k.1 + 1 - 1 = k.1 := by omega
  rw [hindex, dite_eq_left k.isLt]

/-- An active finite transition stores the canonical
successor point in the natural-index adapter, including a first-exit endpoint. -/
theorem canonicalPointNat_succ_eq_nextPointAt_of_active
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin K) (omega : Ω)
    (hactive : attempt.activeAt k.castSucc omega) :
    canonicalPointNat attempt (k.1 + 1) omega =
      nextPointAt h oracle params Q B b k.1
        (attempt.state k.castSucc omega, attempt.batch k.1 omega) := by
  have hpoint := StoppedAttempt.point_succ_of_active attempt k omega hactive
  rw [canonicalPointNat_eq_point attempt (k.1 + 1) (by omega) omega]
  have hfin : (⟨k.1 + 1, by omega⟩ : Fin (K + 1)) = k.succ := by
    apply Fin.ext
    rfl
  rw [hfin]
  exact hpoint

/-- An active finite transition stores the canonical
successor multiplier in the natural-index adapter. -/
theorem canonicalMultiplierNat_succ_eq_nextMultiplierAt_of_active
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin K) (omega : Ω)
    (hactive : attempt.activeAt k.castSucc omega) :
    canonicalMultiplierNat attempt (k.1 + 1) omega =
      nextMultiplierAt h oracle params Q B b k.1
        (attempt.state k.castSucc omega, attempt.batch k.1 omega) := by
  have hmultiplier := StoppedAttempt.multiplier_succ_of_active attempt k omega hactive
  rw [canonicalMultiplierNat_eq_multiplier attempt (k.1 + 1) (by omega) omega]
  have hfin : (⟨k.1 + 1, by omega⟩ : Fin (K + 1)) = k.succ := by
    apply Fin.ext
    rfl
  rw [hfin]
  exact hmultiplier

/-- The finite stopped Lyapunov at an active successor
is exactly the Lyapunov of the actual canonical transition. -/
theorem canonicalFiniteLyapunov_succ_eq_transition_of_active
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin K) (omega : Ω)
    (hactive : attempt.activeAt k.castSucc omega) :
    canonicalFiniteLyapunov attempt (k.1 + 1) omega =
      finiteActiveLyapunov h params
        (nextPointAt h oracle params Q B b k.1
          (attempt.state k.castSucc omega, attempt.batch k.1 omega))
        (nextMultiplierAt h oracle params Q B b k.1
          (attempt.state k.castSucc omega, attempt.batch k.1 omega))
        (baseStepAt h oracle params Q B b k.1
          (attempt.state k.castSucc omega, attempt.batch k.1 omega)) := by
  unfold canonicalFiniteLyapunov
  rw [canonicalPointNat_succ_eq_nextPointAt_of_active attempt k omega hactive,
    canonicalMultiplierNat_succ_eq_nextMultiplierAt_of_active attempt k omega hactive,
    canonicalPreviousStep_succ_eq_baseStep attempt k omega]
  rw [StoppedAttempt.baseStep_eq_activeModelStep attempt k omega hactive]

/-- An active stopped base-step square is the square
of the base step used by the canonical finite transition. -/
theorem activeBaseStepIntegrand_eq_baseStepAt_of_active
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin K) (omega : Ω)
    (hactive : attempt.activeAt k.castSucc omega) :
    activeBaseStepIntegrand attempt k.1 omega =
      ‖baseStepAt h oracle params Q B b k.1
        (attempt.state k.castSucc omega, attempt.batch k.1 omega)‖ ^ 2 := by
  rw [activeBaseStepIntegrand, dite_eq_left k.isLt]
  rw [StoppedAttempt.baseStep_eq_activeModelStep attempt k omega hactive]

/-- The clipped-error square at an active transition is
the square of the finite transition's clipped-estimator error. -/
theorem activeGradientErrorIntegrand_eq_transitionError_of_active
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin K) (omega : Ω)
    (hactive : attempt.activeAt k.castSucc omega) :
    activeGradientErrorIntegrand attempt k.1 omega =
      ‖clippedEstimateAt h oracle Q B b k.1
          (attempt.state k.castSucc omega, attempt.batch k.1 omega) -
        h.objectiveGradientExtension (attempt.point k.castSucc omega)‖ ^ 2 := by
  unfold activeGradientErrorIntegrand
  simp only [dite_eq_left k.isLt]
  have hfin : (⟨k.1, Nat.lt_succ_of_lt k.isLt⟩ : Fin (K + 1)) = k.castSucc := by
    apply Fin.ext
    rfl
  rw [hfin]
  rw [ite_eq_left hactive]

/-- An active successor's canonical Lyapunov value can
be read directly from the finite stopped state and base step. -/
theorem canonicalFiniteLyapunov_succ_eq_finiteState_of_active
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin K) (omega : Ω)
    (hactive : attempt.activeAt k.castSucc omega) :
    canonicalFiniteLyapunov attempt (k.1 + 1) omega =
      finiteActiveLyapunov h params
        (attempt.point k.succ omega)
        (attempt.multiplier k.succ omega)
        (attempt.baseStep k omega) := by
  have hbridge := canonicalFiniteLyapunov_succ_eq_transition_of_active
    attempt k omega hactive
  have hpoint := StoppedAttempt.point_succ_of_active attempt k omega hactive
  have hmultiplier := StoppedAttempt.multiplier_succ_of_active attempt k omega hactive
  have hbaseStep := StoppedAttempt.baseStep_eq_activeModelStep attempt k omega hactive
  rw [← hpoint, ← hmultiplier, ← hbaseStep] at hbridge
  exact hbridge

/-- An active stopped step square is the square used by
the corresponding finite transition. -/
theorem activeBaseStepIntegrand_eq_stepSquare_of_active
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin K) (omega : Ω)
    (hactive : attempt.activeAt k.castSucc omega) :
    activeBaseStepIntegrand attempt k.1 omega =
      ‖attempt.baseStep k omega‖ ^ 2 := by
  rw [activeBaseStepIntegrand_eq_baseStepAt_of_active attempt k omega hactive]
  rw [← StoppedAttempt.baseStep_eq_activeModelStep attempt k omega hactive]

/-- On an active transition the clipped estimator error
is measured against the ordinary objective gradient. -/
theorem activeGradientErrorIntegrand_eq_gradientErrorSquare_of_active
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin K) (omega : Ω)
    (hactive : attempt.activeAt k.castSucc omega) :
    activeGradientErrorIntegrand attempt k.1 omega =
      ‖clippedEstimateAt h oracle Q B b k.1
          (attempt.state k.castSucc omega, attempt.batch k.1 omega) -
        gradient f (attempt.point k.castSucc omega)‖ ^ 2 := by
  rw [activeGradientErrorIntegrand_eq_transitionError_of_active attempt k omega hactive]
  rw [h.objectiveGradientExtension_eq
    (StoppedAttemptAnalysis.point_mem_region_of_active attempt k.castSucc omega
      hactive)]

/-- Adding the nonnegative preceding-step correction
preserves the uniform Lyapunov lower bound. -/
theorem finiteActiveLyapunov_lowerBound
    (h : EqualityConstrained.Regularity f c)
    (params : LALM.Parameters h x₀ multiplier₀)
    (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (previousStep : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ h.region)
    (hmultiplier : ‖multiplier‖ ≤ params.multiplierBound) :
    LALM.lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho ≤
      finiteActiveLyapunov h params x multiplier previousStep := by
  have hlower := LALM.augmentedLagrangian_lowerBound
    h params.rho x multiplier params.multiplierBound
      params.spec.1.2.2.1 hx hmultiplier (by positivity)
  have hconstantNonneg :
      0 ≤ LALM.multiplierPrimalConstant h params.delta params.beta params.rho
        params.multiplierBound := by
    rw [LALM.multiplierPrimalConstant_def]
    positivity
  have hcorrectionNonneg :
      0 ≤ (LALM.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) * ‖previousStep‖ ^ 2 :=
    mul_nonneg (div_nonneg hconstantNonneg params.spec.1.2.2.1.le)
      (sq_nonneg _)
  rw [LALM.lyapunovLowerBoundValue_def, finiteActiveLyapunov]
  linarith

/-- For a bounded multiplier, the finite Lyapunov value plus the multiplier
correction bounds the objective at the same point. -/
theorem objective_le_finiteActiveLyapunov_add_multiplierCorrection
    (h : EqualityConstrained.Regularity f c)
    (params : LALM.Parameters h x₀ multiplier₀)
    (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (previousStep : EuclideanSpace ℝ (Fin n))
    (hmultiplier : ‖multiplier‖ ≤ params.multiplierBound) :
    f x ≤ finiteActiveLyapunov h params x multiplier previousStep +
      params.multiplierBound ^ 2 / (2 * params.rho) := by
  have hrho : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  have hboundNonneg : (0 : ℝ) ≤ params.multiplierBound := by positivity
  have hinner :
      -(‖multiplier‖ * ‖c x‖) ≤ ⟪multiplier, c x⟫_ℝ :=
    neg_le_of_abs_le (abs_real_inner_le_norm multiplier (c x))
  have hyoung :
      2 * ‖c x‖ * ‖multiplier‖ ≤
        params.rho * ‖c x‖ ^ 2 +
          (params.rho : ℝ)⁻¹ * ‖multiplier‖ ^ 2 :=
    two_mul_le_add_mul_sq hrho
  have hyoungHalf :
      ‖multiplier‖ * ‖c x‖ ≤
        params.rho / 2 * ‖c x‖ ^ 2 +
          ‖multiplier‖ ^ 2 / (2 * params.rho) := by
    have hdivided := div_le_div_of_nonneg_right hyoung
      (by norm_num : (0 : ℝ) ≤ 2)
    calc
      ‖multiplier‖ * ‖c x‖ =
          (2 * ‖c x‖ * ‖multiplier‖) / 2 := by ring
      _ ≤ (params.rho * ‖c x‖ ^ 2 +
          (params.rho : ℝ)⁻¹ * ‖multiplier‖ ^ 2) / 2 := hdivided
      _ = params.rho / 2 * ‖c x‖ ^ 2 +
          ‖multiplier‖ ^ 2 / (2 * params.rho) := by
        field_simp [hrho.ne']
  have hmultiplierSq :
      ‖multiplier‖ ^ 2 ≤ (params.multiplierBound : ℝ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hboundNonneg).2 hmultiplier
  have hmultiplierDiv :
      ‖multiplier‖ ^ 2 / (2 * (params.rho : ℝ)) ≤
        (params.multiplierBound : ℝ) ^ 2 / (2 * params.rho) :=
    (div_le_div_iff_of_pos_right (mul_pos (by norm_num) hrho)).2
      hmultiplierSq
  have hconstraintLower :
      -(params.multiplierBound ^ 2 / (2 * (params.rho : ℝ))) ≤
        ⟪multiplier, c x⟫_ℝ + params.rho / 2 * ‖c x‖ ^ 2 := by
    linarith
  have hconstantNonneg :
      0 ≤ LALM.multiplierPrimalConstant h params.delta params.beta params.rho
        params.multiplierBound := by
    rw [LALM.multiplierPrimalConstant_def]
    positivity
  have hcorrectionNonneg :
      0 ≤ (LALM.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) * ‖previousStep‖ ^ 2 :=
    mul_nonneg (div_nonneg hconstantNonneg hrho.le) (sq_nonneg _)
  rw [finiteActiveLyapunov, LALM.augmentedLagrangian_def]
  linarith

/-- A bounded first transition with the actual
multiplier update puts its Lyapunov value below the deterministic initial
potential. -/
theorem finiteActiveLyapunov_le_initialPotentialBound
    (h : EqualityConstrained.Regularity f c)
    (params : LALM.Parameters h x₀ multiplier₀)
    (x₁ : EuclideanSpace ℝ (Fin n))
    (multiplierZero multiplierOne : EuclideanSpace ℝ (Fin m))
    (step : EuclideanSpace ℝ (Fin n))
    (hsegment : segment ℝ x₀ x₁ ⊆ h.region)
    (hdisplacement : x₁ - x₀ = step)
    (hupdate : multiplierOne =
      multiplierZero + (params.rho : ℝ) • c x₁)
    (hstep : ‖step‖ ≤ params.delta)
    (hmultiplierZero : ‖multiplierZero‖ ≤ params.multiplierBound)
    (hmultiplierOne : ‖multiplierOne‖ ≤ params.multiplierBound) :
    finiteActiveLyapunov h params x₁ multiplierOne step ≤
      LALM.Base.initialPotentialBound h params := by
  have hobjectiveIncrement :
      ‖f x₁ - f x₀‖ ≤ h.gradientBound * ‖x₁ - x₀‖ := by
    apply (convex_segment x₀ x₁).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ)
    · intro u hu
      exact h.differentiableAt_objective (hsegment hu)
    · intro u hu
      simpa only [← toDual_gradient, LinearIsometryEquiv.norm_map] using
        h.norm_gradient_le u (hsegment hu)
    · exact left_mem_segment ℝ x₀ x₁
    · exact right_mem_segment ℝ x₀ x₁
  have hsignedObjective : f x₁ - f x₀ ≤ ‖f x₁ - f x₀‖ := by
    simpa only [Real.norm_eq_abs] using le_abs_self (f x₁ - f x₀)
  have hobjective : f x₁ ≤ f x₀ + h.gradientBound * params.delta := by
    have hgradientStep :
        (h.gradientBound : ℝ) * ‖step‖ ≤ h.gradientBound * params.delta :=
      mul_le_mul_of_nonneg_left hstep (NNReal.coe_nonneg h.gradientBound)
    rw [hdisplacement] at hobjectiveIncrement
    linarith
  have hresidualIdentity :
      (params.rho : ℝ) • c x₁ = multiplierOne - multiplierZero := by
    rw [hupdate]
    module
  have hrho : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  have hscaledResidual :
      params.rho * ‖c x₁‖ ≤ 2 * params.multiplierBound := by
    calc
      params.rho * ‖c x₁‖ = ‖(params.rho : ℝ) • c x₁‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrho]
      _ = ‖multiplierOne - multiplierZero‖ := congrArg norm hresidualIdentity
      _ ≤ ‖multiplierOne‖ + ‖multiplierZero‖ := norm_sub_le _ _
      _ ≤ 2 * params.multiplierBound := by linarith
  have hboundNonneg : (0 : ℝ) ≤ params.multiplierBound := by positivity
  have hinnerBound :
      ⟪multiplierOne, c x₁⟫_ℝ ≤
        params.multiplierBound * ‖c x₁‖ := by
    calc
      ⟪multiplierOne, c x₁⟫_ℝ ≤ ‖multiplierOne‖ * ‖c x₁‖ :=
        real_inner_le_norm _ _
      _ ≤ params.multiplierBound * ‖c x₁‖ :=
        mul_le_mul_of_nonneg_right hmultiplierOne (norm_nonneg _)
  have hinnerScaled :
      params.rho * ⟪multiplierOne, c x₁⟫_ℝ ≤
        2 * params.multiplierBound ^ 2 := by
    have hinnerRho := mul_le_mul_of_nonneg_left hinnerBound hrho.le
    have hresidualBound :=
      mul_le_mul_of_nonneg_left hscaledResidual hboundNonneg
    nlinarith
  have hscaledResidualSq :
      (params.rho * ‖c x₁‖) ^ 2 ≤
        (2 * params.multiplierBound) ^ 2 :=
    (sq_le_sq₀ (mul_nonneg hrho.le (norm_nonneg _))
      (mul_nonneg (by norm_num) hboundNonneg)).2 hscaledResidual
  have hconstraintContribution :
      ⟪multiplierOne, c x₁⟫_ℝ +
          params.rho / 2 * ‖c x₁‖ ^ 2 ≤
        4 * params.multiplierBound ^ 2 / params.rho := by
    apply (le_div_iff₀ hrho).2
    nlinarith
  have hconstantNonneg :
      0 ≤ LALM.multiplierPrimalConstant h params.delta params.beta params.rho
        params.multiplierBound := by
    rw [LALM.multiplierPrimalConstant_def]
    positivity
  have hstepSq : ‖step‖ ^ 2 ≤ (params.delta : ℝ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (NNReal.coe_nonneg _)).2 hstep
  have hcorrection :
      (LALM.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) * ‖step‖ ^ 2 ≤
        (LALM.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) * params.delta ^ 2 :=
    mul_le_mul_of_nonneg_left hstepSq
      (div_nonneg hconstantNonneg hrho.le)
  rw [finiteActiveLyapunov, LALM.augmentedLagrangian_def,
    LALM.Base.initialPotentialBound_def]
  linarith

/-- The actual first stopped transition has the
deterministic initial Lyapunov upper bound whenever the canonical prefix
invariant holds. -/
theorem canonicalFiniteLyapunov_one_le_initialPotentialBound
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (invariant : FiniteStoppedPrefixInvariant attempt)
    (hK : 1 ≤ K) (omega : Ω) :
    canonicalFiniteLyapunov attempt 1 omega ≤
      LALM.Base.initialPotentialBound h params := by
  let kZero : Fin K := ⟨0, by omega⟩
  have hprefixPos := canonicalPrefixLength_pos attempt hK omega
  have hkPrefix : kZero.1 < canonicalPrefixLength attempt omega := by
    dsimp only [kZero]
    omega
  have hactive : attempt.activeAt kZero.castSucc omega :=
    (activeAt_iff_lt_canonicalPrefixLength attempt omega kZero.1 kZero.isLt).2
      hkPrefix
  have hstep := invariant.step_bound omega kZero hkPrefix
  have hpointZero : attempt.point kZero.castSucc omega = x₀ := by
    unfold StoppedAttempt.point
    have hindex : kZero.castSucc =
        (⟨0, Nat.zero_lt_succ K⟩ : Fin (K + 1)) := by
      apply Fin.ext
      rfl
    rw [hindex]
    rw [attempt.state_zero]
  have hdisplacement :
      attempt.point kZero.succ omega - x₀ = attempt.baseStep kZero omega := by
    unfold StoppedAttempt.baseStep
    rw [hpointZero]
  have hstepDistance :
      dist x₀ (attempt.point kZero.succ omega) ≤ params.delta := by
    calc
      dist x₀ (attempt.point kZero.succ omega) =
          dist (attempt.point kZero.succ omega) x₀ := dist_comm _ _
      _ = ‖attempt.point kZero.succ omega - x₀‖ := by rw [dist_eq_norm]
      _ = ‖attempt.baseStep kZero omega‖ := congrArg norm hdisplacement
      _ ≤ params.delta := hstep
  have hsegment :
      segment ℝ x₀ (attempt.point kZero.succ omega) ⊆ h.region := by
    intro y hy
    apply attempt.region_condition.thickening_subset
    apply Metric.mem_cthickening_of_dist_le y x₀ params.delta X
      attempt.initial_mem
    exact (Metric.mem_closedBall.mp
      (segment_subset_closedBall_left x₀
        (attempt.point kZero.succ omega) hy)).trans hstepDistance
  have hmultiplierZero := invariant.multiplier_bound omega kZero.castSucc (by
    change 0 ≤ canonicalPrefixLength attempt omega
    omega)
  have hmultiplierOne := invariant.multiplier_bound omega kZero.succ (by
    change 1 ≤ canonicalPrefixLength attempt omega
    exact hprefixPos)
  have hupdate := multiplier_succ_eq_actual_of_prefix_invariant
    attempt invariant omega kZero hkPrefix
  have hbridge :=
    canonicalFiniteLyapunov_succ_eq_transition_of_active
      attempt kZero omega hactive
  have hpoint := StoppedAttempt.point_succ_of_active attempt kZero omega hactive
  have hmultiplier :=
    StoppedAttempt.multiplier_succ_of_active attempt kZero omega hactive
  have hbaseStep :=
    StoppedAttempt.baseStep_eq_activeModelStep attempt kZero omega hactive
  rw [← hpoint, ← hmultiplier, ← hbaseStep] at hbridge
  have hinitial := finiteActiveLyapunov_le_initialPotentialBound h params
    (attempt.point kZero.succ omega)
    (attempt.multiplier kZero.castSucc omega)
    (attempt.multiplier kZero.succ omega)
    (attempt.baseStep kZero omega) hsegment hdisplacement hupdate hstep
    hmultiplierZero hmultiplierOne
  rw [← hbridge] at hinitial
  simpa only [kZero, Nat.zero_add] using hinitial

/-- The actual endpoint of the canonical stopped prefix has the
uniform Lyapunov lower bound. This includes the first endpoint outside `X`,
which remains inside the buffered regularity region. -/
theorem canonicalFiniteLyapunov_lowerBound_of_prefixInvariant
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (invariant : FiniteStoppedPrefixInvariant attempt)
    (hK : 1 ≤ K) (omega : Ω) :
    LALM.lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho ≤
      canonicalFiniteLyapunov attempt
        (canonicalPrefixLength attempt omega) omega := by
  let N : ℕ := canonicalPrefixLength attempt omega
  have hNpos : 1 ≤ N := by
    simpa only [N] using canonicalPrefixLength_pos attempt hK omega
  have hNle : N ≤ K := by
    simpa only [N] using canonicalPrefixLength_le attempt omega
  let k : Fin K := ⟨N - 1, by omega⟩
  have hkprefix : k.1 < canonicalPrefixLength attempt omega := by
    dsimp only [k, N]
    omega
  have hactive : attempt.activeAt k.castSucc omega :=
    (activeAt_iff_lt_canonicalPrefixLength attempt omega k.1 k.isLt).2
      hkprefix
  have hendpointRegion :=
    endpoint_mem_region_of_prefix_invariant attempt invariant omega k hkprefix
  have hpoint := StoppedAttempt.point_succ_of_active attempt k omega hactive
  have hendpointIndex :
      k.succ = (⟨N, Nat.lt_succ_iff.mpr hNle⟩ : Fin (K + 1)) := by
    apply Fin.ext
    change (N - 1) + 1 = N
    omega
  have hx : canonicalPointNat attempt N omega ∈ h.region := by
    rw [canonicalPointNat_eq_point attempt N hNle omega]
    rw [← hendpointIndex, hpoint]
    exact hendpointRegion
  have hmultiplier :
      ‖canonicalMultiplierNat attempt N omega‖ ≤ params.multiplierBound := by
    rw [canonicalMultiplierNat_eq_multiplier attempt N hNle omega]
    apply invariant.multiplier_bound omega
      (⟨N, Nat.lt_succ_iff.mpr hNle⟩ : Fin (K + 1))
    exact le_rfl
  have hlower := finiteActiveLyapunov_lowerBound h params
    (canonicalPointNat attempt N omega)
    (canonicalMultiplierNat attempt N omega)
    (canonicalPreviousStep attempt N omega) hx hmultiplier
  simpa only [canonicalFiniteLyapunov, N] using hlower

/-- After the canonical active prefix, every padded
base-step square vanishes by the absorbing stopped transition. -/
theorem activeBaseStepIntegrand_eq_zero_of_canonicalPrefix_le
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (omega : Ω) (k : ℕ)
    (hkPrefix : canonicalPrefixLength attempt omega ≤ k) (hkK : k < K) :
    activeBaseStepIntegrand attempt k omega = 0 := by
  let kFin : Fin K := ⟨k, hkK⟩
  have hnotActive : ¬ attempt.activeAt kFin.castSucc omega := by
    have hindex : kFin.castSucc =
        (⟨k, Nat.lt_succ_of_lt hkK⟩ : Fin (K + 1)) := by
      apply Fin.ext
      rfl
    rw [hindex]
    rw [activeAt_iff_lt_canonicalPrefixLength attempt omega k hkK]
    exact Nat.not_lt_of_ge hkPrefix
  have hfrozen :=
    StoppedAttempt.frozen_successor_of_inactive attempt kFin omega hnotActive
  rw [activeBaseStepIntegrand, dite_eq_left hkK]
  change ‖attempt.baseStep kFin omega‖ ^ 2 = 0
  rw [hfrozen.2.2, norm_zero]
  norm_num

/-- After the canonical active prefix, every padded
clipped-estimator error square vanishes without reading an inactive oracle
transition. -/
theorem activeGradientErrorIntegrand_eq_zero_of_canonicalPrefix_le
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (omega : Ω) (k : ℕ)
    (hkPrefix : canonicalPrefixLength attempt omega ≤ k) (hkK : k < K) :
    activeGradientErrorIntegrand attempt k omega = 0 := by
  have hnotActive :
      ¬ attempt.activeAt ⟨k, Nat.lt_succ_of_lt hkK⟩ omega := by
    rw [activeAt_iff_lt_canonicalPrefixLength attempt omega k hkK]
    exact Nat.not_lt_of_ge hkPrefix
  rw [activeGradientErrorIntegrand, dite_eq_left hkK, ite_eq_right hnotActive]

/-- The actual index-zero base-step square is bounded
by the localization radius recorded in the canonical prefix invariant. -/
theorem canonicalInitialBaseStepIntegrand_le
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (invariant : FiniteStoppedPrefixInvariant attempt)
    (hK : 1 ≤ K) (omega : Ω) :
    activeBaseStepIntegrand attempt 0 omega ≤ (params.delta : ℝ) ^ 2 := by
  let kZero : Fin K := ⟨0, by omega⟩
  have hprefixPos := canonicalPrefixLength_pos attempt hK omega
  have hstep : ‖attempt.baseStep kZero omega‖ ≤ params.delta :=
    invariant.step_bound omega kZero (by
      dsimp only [kZero]
      omega)
  rw [activeBaseStepIntegrand, dite_eq_left (by omega : 0 < K)]
  change ‖attempt.baseStep kZero omega‖ ^ 2 ≤ (params.delta : ℝ) ^ 2
  exact (sq_le_sq₀ (norm_nonneg _) (NNReal.coe_nonneg _)).2 hstep

/-- The finite stopped prefix invariant implies the positive-index
Lyapunov descent claimed for the actual canonical stopped trajectory. -/
theorem canonicalFiniteLyapunovDescent_of_prefixInvariant
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (invariant : FiniteStoppedPrefixInvariant attempt)
    (omega : Ω) {k : ℕ}
    (hkPos : 1 ≤ k)
    (hkPrefix : k < canonicalPrefixLength attempt omega) :
    canonicalFiniteLyapunov attempt (k + 1) omega ≤
      canonicalFiniteLyapunov attempt k omega -
        (params.beta / 4) * activeBaseStepIntegrand attempt k omega +
        LALM.Base.lyapunovErrorConstant h params *
          (activeGradientErrorIntegrand attempt k omega +
            activeGradientErrorIntegrand attempt (k - 1) omega) := by
  have hprefixLe : canonicalPrefixLength attempt omega ≤ K :=
    canonicalPrefixLength_le attempt omega
  have hK : 1 ≤ K := by omega
  let previous : Fin K := ⟨k - 1, by omega⟩
  let current : Fin K := ⟨k, by omega⟩
  have hpreviousPrefix : previous.1 < canonicalPrefixLength attempt omega := by
    dsimp only [previous]
    omega
  have hcurrentPrefix : current.1 < canonicalPrefixLength attempt omega := by
    dsimp only [current]
    exact hkPrefix
  have hactivePrevious : attempt.activeAt previous.castSucc omega :=
    (activeAt_iff_lt_canonicalPrefixLength attempt omega previous.1 previous.isLt).2
      hpreviousPrefix
  have hactiveCurrent : attempt.activeAt current.castSucc omega :=
    (activeAt_iff_lt_canonicalPrefixLength attempt omega current.1 current.isLt).2
      hcurrentPrefix
  have hprevSucc : previous.succ = current.castSucc := by
    apply Fin.ext
    change (k - 1) + 1 = k
    omega
  have hpointPreviousSucc :
      attempt.point previous.succ omega =
        attempt.point previous.castSucc omega + attempt.baseStep previous omega := by
    unfold StoppedAttempt.baseStep
    calc
      attempt.point previous.succ omega =
          (attempt.point previous.succ omega - attempt.point previous.castSucc omega) +
            attempt.point previous.castSucc omega :=
        (sub_add_cancel (attempt.point previous.succ omega)
          (attempt.point previous.castSucc omega)).symm
      _ = attempt.point previous.castSucc omega +
          (attempt.point previous.succ omega - attempt.point previous.castSucc omega) :=
        add_comm _ _
  have hpoint :
      attempt.point current.castSucc omega =
        attempt.point previous.castSucc omega + attempt.baseStep previous omega := by
    rw [← hprevSucc]
    exact hpointPreviousSucc
  have hpointCurrentSucc :
      attempt.point current.succ omega =
        attempt.point current.castSucc omega + attempt.baseStep current omega := by
    unfold StoppedAttempt.baseStep
    module
  have hpreviousStep : ‖attempt.baseStep previous omega‖ ≤ params.delta :=
    invariant.step_bound omega previous hpreviousPrefix
  have hcurrentStep : ‖attempt.baseStep current omega‖ ≤ params.delta :=
    invariant.step_bound omega current hcurrentPrefix
  have hpreviousMultiplier :
      ‖attempt.multiplier previous.castSucc omega‖ ≤ params.multiplierBound := by
    apply invariant.multiplier_bound omega previous.castSucc
    change k - 1 ≤ canonicalPrefixLength attempt omega
    omega
  have hcurrentMultiplier :
      ‖attempt.multiplier current.castSucc omega‖ ≤ params.multiplierBound := by
    apply invariant.multiplier_bound omega current.castSucc
    change k ≤ canonicalPrefixLength attempt omega
    omega
  have hmultiplierPreviousUpdate :=
    multiplier_succ_eq_actual_of_prefix_invariant attempt invariant omega previous
      hpreviousPrefix
  have hmultiplierUpdate :
      attempt.multiplier current.castSucc omega =
        baseNextMultiplier c params.rho
          (attempt.point previous.castSucc omega)
          (attempt.multiplier previous.castSucc omega)
          (attempt.baseStep previous omega) := by
    rw [baseNextMultiplier_def, ← hpointPreviousSucc, ← hprevSucc]
    exact hmultiplierPreviousUpdate
  have hpreviousPointMem : attempt.point previous.castSucc omega ∈ X :=
    StoppedAttemptAnalysis.point_mem_of_active attempt previous.castSucc omega
      hactivePrevious
  have hcurrentPointMem : attempt.point current.castSucc omega ∈ X :=
    StoppedAttemptAnalysis.point_mem_of_active attempt current.castSucc omega
      hactiveCurrent
  have hsegmentPrevious := segment_subset_region_of_mem_X_of_step_bound attempt
    (attempt.point previous.castSucc omega) (attempt.baseStep previous omega)
    hpreviousPointMem hpreviousStep
  have hsegmentCurrent := segment_subset_region_of_mem_X_of_step_bound attempt
    (attempt.point current.castSucc omega) (attempt.baseStep current omega)
    hcurrentPointMem hcurrentStep
  have hpreviousMinimizes :=
    activeBaseStep_minimizes_model_of_active attempt previous omega hactivePrevious
  have hcurrentMinimizes :=
    activeBaseStep_minimizes_model_of_active attempt current omega hactiveCurrent
  have hdescent :=
    baseFiniteLyapunovDescent_of_adjacentTransitions
      (f := f) (c := c) h params
      (attempt.point previous.castSucc omega)
      (attempt.point current.castSucc omega)
      (attempt.multiplier previous.castSucc omega)
      (attempt.multiplier current.castSucc omega)
      (clippedEstimateAt h oracle Q B b previous.1
        (attempt.state previous.castSucc omega, attempt.batch previous.1 omega))
      (clippedEstimateAt h oracle Q B b current.1
        (attempt.state current.castSucc omega, attempt.batch current.1 omega))
      (attempt.baseStep previous omega) (attempt.baseStep current omega)
      hpreviousMinimizes hcurrentMinimizes hpoint hmultiplierUpdate
      hsegmentPrevious hsegmentCurrent hpreviousStep hcurrentStep
      hpreviousMultiplier hcurrentMultiplier
  have hnextMultiplierCurrentActual :
      attempt.multiplier current.succ omega =
        baseNextMultiplier c params.rho
          (attempt.point current.castSucc omega)
          (attempt.multiplier current.castSucc omega)
          (attempt.baseStep current omega) := by
    rw [baseNextMultiplier_def, ← hpointCurrentSucc]
    exact multiplier_succ_eq_actual_of_prefix_invariant attempt invariant omega
      current hcurrentPrefix
  have hlyapunovCurrent :=
    canonicalFiniteLyapunov_succ_eq_finiteState_of_active attempt current omega
      hactiveCurrent
  have hlyapunovPrevious :=
    canonicalFiniteLyapunov_succ_eq_finiteState_of_active attempt previous omega
      hactivePrevious
  have hpreviousIndex : previous.1 + 1 = k := by
    dsimp only [previous]
    omega
  have hlyapunovAtK :
      canonicalFiniteLyapunov attempt k omega =
        finiteActiveLyapunov h params
          (attempt.point previous.succ omega)
          (attempt.multiplier previous.succ omega)
          (attempt.baseStep previous omega) := by
    simpa only [hpreviousIndex] using hlyapunovPrevious
  have hcurrentStateLyapunov :
      finiteActiveLyapunov h params
          (attempt.point current.castSucc omega)
          (attempt.multiplier current.castSucc omega)
          (attempt.baseStep previous omega) =
        canonicalFiniteLyapunov attempt k omega := by
    simpa only [hprevSucc] using hlyapunovAtK.symm
  have hcurrentStepEnergy :=
    activeBaseStepIntegrand_eq_stepSquare_of_active attempt current omega
      hactiveCurrent
  have hcurrentErrorEnergy :=
    activeGradientErrorIntegrand_eq_gradientErrorSquare_of_active attempt current
      omega hactiveCurrent
  have hpreviousErrorEnergy :=
    activeGradientErrorIntegrand_eq_gradientErrorSquare_of_active attempt previous
      omega hactivePrevious
  have hcurrentCanonicalLyapunov :
      canonicalFiniteLyapunov attempt (k + 1) omega =
        finiteActiveLyapunov h params
          (attempt.point current.castSucc omega + attempt.baseStep current omega)
          (baseNextMultiplier c params.rho
            (attempt.point current.castSucc omega)
            (attempt.multiplier current.castSucc omega)
            (attempt.baseStep current omega))
          (attempt.baseStep current omega) := by
    rw [← hpointCurrentSucc, ← hnextMultiplierCurrentActual]
    simpa only [current] using hlyapunovCurrent
  calc
    canonicalFiniteLyapunov attempt (k + 1) omega =
        finiteActiveLyapunov h params
          (attempt.point current.castSucc omega + attempt.baseStep current omega)
          (baseNextMultiplier c params.rho
            (attempt.point current.castSucc omega)
            (attempt.multiplier current.castSucc omega)
            (attempt.baseStep current omega))
          (attempt.baseStep current omega) := hcurrentCanonicalLyapunov
    _ ≤ finiteActiveLyapunov h params
          (attempt.point current.castSucc omega)
          (attempt.multiplier current.castSucc omega)
          (attempt.baseStep previous omega) -
        (params.beta / 4) * ‖attempt.baseStep current omega‖ ^ 2 +
        LALM.Base.lyapunovErrorConstant h params *
          (‖clippedEstimateAt h oracle Q B b current.1
              (attempt.state current.castSucc omega, attempt.batch current.1 omega) -
            gradient f (attempt.point current.castSucc omega)‖ ^ 2 +
            ‖clippedEstimateAt h oracle Q B b previous.1
              (attempt.state previous.castSucc omega, attempt.batch previous.1 omega) -
            gradient f (attempt.point previous.castSucc omega)‖ ^ 2) := hdescent
    _ = canonicalFiniteLyapunov attempt k omega -
        (params.beta / 4) * activeBaseStepIntegrand attempt k omega +
        LALM.Base.lyapunovErrorConstant h params *
          (activeGradientErrorIntegrand attempt k omega +
            activeGradientErrorIntegrand attempt (k - 1) omega) := by
      rw [hcurrentStateLyapunov, ← hcurrentStepEnergy, ← hcurrentErrorEnergy,
        ← hpreviousErrorEnergy]

/-- Each natural-index canonical point observable is
measurable, with the finite stopped point used inside the horizon and zero
padding beyond it. -/
theorem measurable_canonicalPointNat
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X) (k : ℕ) :
    Measurable (canonicalPointNat attempt k) := by
  by_cases hk : k ≤ K
  · have heq : canonicalPointNat attempt k =
        attempt.point ⟨k, Nat.lt_succ_iff.mpr hk⟩ := by
      funext omega
      exact canonicalPointNat_eq_point attempt k hk omega
    rw [heq]
    exact measurable_point attempt ⟨k, Nat.lt_succ_iff.mpr hk⟩
  · have heq : canonicalPointNat attempt k =
        fun _ : Ω ↦ (0 : EuclideanSpace ℝ (Fin n)) := by
      funext omega
      simp only [canonicalPointNat, dite_eq_right hk]
    rw [heq]
    exact measurable_const

/-- Each natural-index canonical multiplier observable
is measurable, with zero padding beyond the finite stopped horizon. -/
theorem measurable_canonicalMultiplierNat
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X) (k : ℕ) :
    Measurable (canonicalMultiplierNat attempt k) := by
  by_cases hk : k ≤ K
  · have heq : canonicalMultiplierNat attempt k =
        attempt.multiplier ⟨k, Nat.lt_succ_iff.mpr hk⟩ := by
      funext omega
      exact canonicalMultiplierNat_eq_multiplier attempt k hk omega
    rw [heq]
    unfold StoppedAttempt.multiplier
    exact measurable_fst.comp
      (measurable_snd.comp
        (measurable_snd.comp
          (measurable_snd.comp
            (attempt.measurable_state ⟨k, Nat.lt_succ_iff.mpr hk⟩))))
  · have heq : canonicalMultiplierNat attempt k =
        fun _ : Ω ↦ (0 : EuclideanSpace ℝ (Fin m)) := by
      funext omega
      simp only [canonicalMultiplierNat, dite_eq_right hk]
    rw [heq]
    exact measurable_const

/-- The stopped prefix invariant places the natural-index successor of each active
transition in the regularity region, including a retained first-exit point. -/
theorem canonicalPointNat_succ_mem_region_of_prefixInvariant
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (invariant : FiniteStoppedPrefixInvariant attempt)
    (omega : Ω) {k : ℕ}
    (hkPrefix : k < canonicalPrefixLength attempt omega) :
    canonicalPointNat attempt (k + 1) omega ∈ h.region := by
  have hkK : k < K := lt_of_lt_of_le hkPrefix (canonicalPrefixLength_le attempt omega)
  let i : Fin K := ⟨k, hkK⟩
  have hactive : attempt.activeAt i.castSucc omega :=
    (activeAt_iff_lt_canonicalPrefixLength attempt omega k hkK).2 hkPrefix
  change canonicalPointNat attempt (i.val + 1) omega ∈ h.region
  rw [canonicalPointNat_succ_eq_nextPointAt_of_active attempt i omega hactive]
  exact endpoint_mem_region_of_prefix_invariant attempt invariant omega i hkPrefix

end LALM.FiniteStopped.StoppedAttemptAnalysis

end

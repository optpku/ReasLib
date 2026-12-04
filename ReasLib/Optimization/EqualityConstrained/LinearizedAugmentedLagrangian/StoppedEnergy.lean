module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedAttempt
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Estimator and step energies of a finite stopped attempt

The error integrands measure the squared raw and clipped estimator errors on
active transitions and vanish elsewhere. Clipping contracts the error on the
activity event. The stopped endpoint displacement equals the base step, so their
squared norms and mean squares agree.

The module supplies measurability and integrability estimates for these quantities
and relates finite sums of pathwise energies to sums of their mean squares.
-/

public section

open MeasureTheory
open scoped BigOperators NNReal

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

/-- The squared raw-estimator error against the measurable objective-gradient
extension at an active transition. It is zero off the activity event and at
indices outside the horizon. -/
@[expose] noncomputable def activeRawGradientErrorIntegrand
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (omega : Ω) : ℝ :=
  if hk : k < K then
    @ite ℝ (attempt.activeAt ⟨k, Nat.lt_succ_of_lt hk⟩ omega)
        (Classical.propDecidable _) (
      ‖rawEstimateAt oracle Q B b k
          (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega).2.1
          (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega).2.2.1
          (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega).2.2.2.2
          (attempt.batch k omega) -
        h.objectiveGradientExtension
          (attempt.point ⟨k, Nat.lt_succ_of_lt hk⟩ omega)‖ ^ 2) 0
  else 0

/-- The squared clipped-estimator error against the measurable objective-gradient
extension at an active transition. It is zero off the activity event and at
indices outside the horizon. -/
@[expose] noncomputable def activeGradientErrorIntegrand
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (omega : Ω) : ℝ :=
  if hk : k < K then
    @ite ℝ (attempt.activeAt ⟨k, Nat.lt_succ_of_lt hk⟩ omega)
        (Classical.propDecidable _) (
      ‖clippedEstimateAt h oracle Q B b k
          (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega,
            attempt.batch k omega) -
        h.objectiveGradientExtension
          (attempt.point ⟨k, Nat.lt_succ_of_lt hk⟩ omega)‖ ^ 2) 0
  else 0

/-- The squared norm of the stopped base step, extended by zero at indices
outside the horizon. -/
@[expose] noncomputable def activeBaseStepIntegrand
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (omega : Ω) : ℝ :=
  if hk : k < K then ‖attempt.baseStep ⟨k, hk⟩ omega‖ ^ 2 else 0

/-- The squared norm of the displacement between the endpoints of a stopped
transition, extended by zero at indices outside the horizon. -/
@[expose] noncomputable def activeDisplacementIntegrand
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (omega : Ω) : ℝ :=
  if hk : k < K then
    ‖attempt.point (⟨k, hk⟩ : Fin K).succ omega -
      attempt.point (⟨k, hk⟩ : Fin K).castSucc omega‖ ^ 2
  else 0

/-- The active raw-estimator error integrand is pointwise nonnegative. -/
theorem activeRawGradientErrorIntegrand_nonneg
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (omega : Ω) :
    0 ≤ activeRawGradientErrorIntegrand attempt k omega := by
  unfold activeRawGradientErrorIntegrand
  split
  · split
    · exact sq_nonneg _
    · exact le_rfl
  · exact le_rfl

/-- The active clipped-estimator error integrand is pointwise nonnegative. -/
theorem activeGradientErrorIntegrand_nonneg
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (omega : Ω) :
    0 ≤ activeGradientErrorIntegrand attempt k omega := by
  unfold activeGradientErrorIntegrand
  split
  · split
    · exact sq_nonneg _
    · exact le_rfl
  · exact le_rfl

/-- The zero-padded stopped base-step square is pointwise nonnegative. -/
theorem activeBaseStepIntegrand_nonneg
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (omega : Ω) :
    0 ≤ activeBaseStepIntegrand attempt k omega := by
  unfold activeBaseStepIntegrand
  split
  · exact sq_nonneg _
  · exact le_rfl

/-- The zero-padded stopped displacement square is pointwise nonnegative. -/
theorem activeDisplacementIntegrand_nonneg
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (omega : Ω) :
    0 ≤ activeDisplacementIntegrand attempt k omega := by
  unfold activeDisplacementIntegrand
  split
  · exact sq_nonneg _
  · exact le_rfl

/-- The active raw-estimator error square is measurable, including the zero
branches for inactive states and indices outside the horizon. -/
theorem measurable_activeRawGradientErrorIntegrand
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) : Measurable (activeRawGradientErrorIntegrand attempt k) := by
  by_cases hk : k < K
  · let kfin : Fin (K + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
    have hstateBatch : Measurable (fun omega ↦
        (attempt.state kfin omega, attempt.batch k omega)) :=
      (attempt.measurable_state kfin).prodMk (attempt.measurable_batch k)
    have hraw : Measurable (fun omega ↦ rawEstimateAt oracle Q B b k
        (attempt.state kfin omega).2.1
        (attempt.state kfin omega).2.2.1
        (attempt.state kfin omega).2.2.2.2
        (attempt.batch k omega)) :=
      (measurable_rawEstimateAt oracle Q B b k).comp hstateBatch
    have hgradient : Measurable (fun omega ↦
        h.objectiveGradientExtension (attempt.point kfin omega)) :=
      h.measurable_objectiveGradientExtension.comp (measurable_point attempt kfin)
    have herror : Measurable (fun omega ↦
        ‖rawEstimateAt oracle Q B b k
            (attempt.state kfin omega).2.1
            (attempt.state kfin omega).2.2.1
            (attempt.state kfin omega).2.2.2.2
            (attempt.batch k omega) -
          h.objectiveGradientExtension (attempt.point kfin omega)‖ ^ 2) :=
      (hraw.sub hgradient).norm.pow_const 2
    have hevent : MeasurableSet {omega | attempt.activeAt kfin omega} :=
      attempt.measurableSet_activeAt kfin
    have heq : activeRawGradientErrorIntegrand attempt k = fun omega ↦
        @ite ℝ (attempt.activeAt kfin omega) (Classical.propDecidable _) (
          ‖rawEstimateAt oracle Q B b k
              (attempt.state kfin omega).2.1
              (attempt.state kfin omega).2.2.1
              (attempt.state kfin omega).2.2.2.2
              (attempt.batch k omega) -
            h.objectiveGradientExtension (attempt.point kfin omega)‖ ^ 2) 0 := by
      funext omega
      simp only [activeRawGradientErrorIntegrand, dite_eq_left hk, kfin]
    rw [heq]
    apply Measurable.ite
    · exact hevent
    · exact herror
    · exact measurable_const
  · have heq : activeRawGradientErrorIntegrand attempt k =
        fun _ : Ω ↦ (0 : ℝ) := by
      funext omega
      rw [activeRawGradientErrorIntegrand, dite_eq_right hk]
    rw [heq]
    exact measurable_const

/-- The active clipped-estimator error square is measurable, including the zero
branches for inactive states and indices outside the horizon. -/
theorem measurable_activeGradientErrorIntegrand
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) : Measurable (activeGradientErrorIntegrand attempt k) := by
  by_cases hk : k < K
  · let kfin : Fin (K + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
    have hstateBatch : Measurable (fun omega ↦
        (attempt.state kfin omega, attempt.batch k omega)) :=
      (attempt.measurable_state kfin).prodMk (attempt.measurable_batch k)
    have hclipped : Measurable (fun omega ↦ clippedEstimateAt h oracle Q B b k
        (attempt.state kfin omega, attempt.batch k omega)) :=
      (measurable_clippedEstimateAt k).comp hstateBatch
    have hgradient : Measurable (fun omega ↦
        h.objectiveGradientExtension (attempt.point kfin omega)) :=
      h.measurable_objectiveGradientExtension.comp (measurable_point attempt kfin)
    have herror : Measurable (fun omega ↦
        ‖clippedEstimateAt h oracle Q B b k
            (attempt.state kfin omega, attempt.batch k omega) -
          h.objectiveGradientExtension (attempt.point kfin omega)‖ ^ 2) :=
      (hclipped.sub hgradient).norm.pow_const 2
    have hevent : MeasurableSet {omega | attempt.activeAt kfin omega} :=
      attempt.measurableSet_activeAt kfin
    have heq : activeGradientErrorIntegrand attempt k = fun omega ↦
        @ite ℝ (attempt.activeAt kfin omega) (Classical.propDecidable _) (
          ‖clippedEstimateAt h oracle Q B b k
              (attempt.state kfin omega, attempt.batch k omega) -
            h.objectiveGradientExtension (attempt.point kfin omega)‖ ^ 2) 0 := by
      funext omega
      simp only [activeGradientErrorIntegrand, dite_eq_left hk, kfin]
    rw [heq]
    apply Measurable.ite
    · exact hevent
    · exact herror
    · exact measurable_const
  · have heq : activeGradientErrorIntegrand attempt k =
        fun _ : Ω ↦ (0 : ℝ) := by
      funext omega
      rw [activeGradientErrorIntegrand, dite_eq_right hk]
    rw [heq]
    exact measurable_const

/-- The zero-padded stopped base-step square is measurable at every index. -/
theorem measurable_activeBaseStepIntegrand
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) : Measurable (activeBaseStepIntegrand attempt k) := by
  by_cases hk : k < K
  · have heq : activeBaseStepIntegrand attempt k = fun omega ↦
        ‖attempt.baseStep ⟨k, hk⟩ omega‖ ^ 2 := by
      funext omega
      rw [activeBaseStepIntegrand, dite_eq_left hk]
    rw [heq]
    exact (measurable_baseStep attempt ⟨k, hk⟩).norm.pow_const 2
  · have heq : activeBaseStepIntegrand attempt k = fun _ : Ω ↦ (0 : ℝ) := by
      funext omega
      rw [activeBaseStepIntegrand, dite_eq_right hk]
    rw [heq]
    exact measurable_const

/-- The zero-padded stopped displacement square is measurable at every index. -/
theorem measurable_activeDisplacementIntegrand
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) : Measurable (activeDisplacementIntegrand attempt k) := by
  by_cases hk : k < K
  · have heq : activeDisplacementIntegrand attempt k = fun omega ↦
        ‖attempt.point (⟨k, hk⟩ : Fin K).succ omega -
          attempt.point (⟨k, hk⟩ : Fin K).castSucc omega‖ ^ 2 := by
      funext omega
      rw [activeDisplacementIntegrand, dite_eq_left hk]
    rw [heq]
    exact ((measurable_point attempt (⟨k, hk⟩ : Fin K).succ).sub
      (measurable_point attempt (⟨k, hk⟩ : Fin K).castSucc)).norm.pow_const 2
  · have heq : activeDisplacementIntegrand attempt k =
        fun _ : Ω ↦ (0 : ℝ) := by
      funext omega
      rw [activeDisplacementIntegrand, dite_eq_right hk]
    rw [heq]
    exact measurable_const

/-- Clipping contracts the active squared estimator error pointwise. Both
integrands are zero off the activity event and outside the horizon. -/
theorem activeGradientErrorIntegrand_le_activeRawGradientErrorIntegrand
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (omega : Ω) :
    activeGradientErrorIntegrand attempt k omega ≤
      activeRawGradientErrorIntegrand attempt k omega := by
  by_cases hk : k < K
  · let kfin : Fin (K + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
    by_cases hactive : attempt.activeAt kfin omega
    · have hx := point_mem_region_of_active attempt kfin omega hactive
      have hgradient :
          ‖gradient f (attempt.point kfin omega)‖ ≤ h.gradientBound :=
        h.norm_gradient_le _ hx
      simp only [activeGradientErrorIntegrand, activeRawGradientErrorIntegrand,
        dite_eq_left hk, kfin, ite_eq_left hactive]
      rw [h.objectiveGradientExtension_eq hx]
      rw [clippedEstimateAt_def]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (SPIDER.norm_clip_sub_le h.gradientBound _ _ hgradient) 2
    · simp only [activeGradientErrorIntegrand, activeRawGradientErrorIntegrand,
        dite_eq_left hk, kfin, ite_eq_right hactive]
      exact le_rfl
  · simp only [activeGradientErrorIntegrand, activeRawGradientErrorIntegrand,
      dite_eq_right hk]
    exact le_rfl

/-- Clipping and active-point localization make the active clipped-estimator
error square integrable under the attempt law at every index. -/
theorem integrable_activeGradientErrorIntegrand
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) : Integrable (activeGradientErrorIntegrand attempt k) P := by
  have hbound (omega : Ω) :
      ‖activeGradientErrorIntegrand attempt k omega‖ ≤
        (2 * (h.gradientBound : ℝ)) ^ 2 := by
    by_cases hk : k < K
    · let kfin : Fin (K + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
      by_cases hactive : attempt.activeAt kfin omega
      · have hx := point_mem_region_of_active attempt kfin omega hactive
        have hclip := SPIDER.norm_clip_le h.gradientBound
          (rawEstimateAt oracle Q B b k
            (attempt.state kfin omega).2.1
            (attempt.state kfin omega).2.2.1
            (attempt.state kfin omega).2.2.2.2
            (attempt.batch k omega))
        have hgradient : ‖gradient f (attempt.point kfin omega)‖ ≤
            h.gradientBound := h.norm_gradient_le _ hx
        have herror :
            ‖clippedEstimateAt h oracle Q B b k
                (attempt.state kfin omega, attempt.batch k omega) -
              h.objectiveGradientExtension (attempt.point kfin omega)‖ ≤
                2 * (h.gradientBound : ℝ) := by
          rw [h.objectiveGradientExtension_eq hx]
          rw [clippedEstimateAt_def]
          calc
            _ ≤ ‖SPIDER.clip h.gradientBound _‖ +
                ‖gradient f (attempt.point kfin omega)‖ := norm_sub_le _ _
            _ ≤ 2 * (h.gradientBound : ℝ) := by linarith
        have hright : 0 ≤ 2 * (h.gradientBound : ℝ) := by positivity
        have hsquare := (sq_le_sq₀ (norm_nonneg _) hright).2 herror
        simp only [activeGradientErrorIntegrand, dite_eq_left hk, kfin,
          ite_eq_left hactive, Real.norm_of_nonneg (sq_nonneg _)]
        exact hsquare
      · simp only [activeGradientErrorIntegrand, dite_eq_left hk, kfin,
          ite_eq_right hactive, norm_zero]
        exact sq_nonneg _
    · simp only [activeGradientErrorIntegrand, dite_eq_right hk, norm_zero]
      exact sq_nonneg _
  exact Integrable.mono' (integrable_const _)
    (measurable_activeGradientErrorIntegrand attempt k).aestronglyMeasurable
    (ae_of_all P hbound)

/-- The active raw-estimator error square is integrable when the unmasked
square is integrable for every witness that the index is within the horizon. -/
theorem integrable_activeRawGradientErrorIntegrand_of_integrable
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ)
    (hraw : ∀ hk : k < K, Integrable (fun omega ↦
      ‖rawEstimateAt oracle Q B b k
          (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega).2.1
          (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega).2.2.1
          (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega).2.2.2.2
          (attempt.batch k omega) -
        h.objectiveGradientExtension
          (attempt.point ⟨k, Nat.lt_succ_of_lt hk⟩ omega)‖ ^ 2) P) :
    Integrable (activeRawGradientErrorIntegrand attempt k) P := by
  by_cases hk : k < K
  · have hmajorant := hraw hk
    refine Integrable.mono' hmajorant
      (measurable_activeRawGradientErrorIntegrand attempt k).aestronglyMeasurable
      (ae_of_all P fun omega ↦ ?_)
    by_cases hactive :
        attempt.activeAt ⟨k, Nat.lt_succ_of_lt hk⟩ omega
    · simp only [activeRawGradientErrorIntegrand, dite_eq_left hk, ite_eq_left hactive,
        Real.norm_of_nonneg (sq_nonneg _)]
      exact le_rfl
    · simp only [activeRawGradientErrorIntegrand, dite_eq_left hk, ite_eq_right hactive,
        norm_zero]
      exact sq_nonneg _
  · have heq : activeRawGradientErrorIntegrand attempt k =
        fun _ : Ω ↦ (0 : ℝ) := by
      funext omega
      rw [activeRawGradientErrorIntegrand, dite_eq_right hk]
    rw [heq]
    exact integrable_const _

/-- The stopped endpoint displacement equals the base step, so their squared
norms agree pointwise, including at indices outside the horizon. -/
theorem activeDisplacementIntegrand_eq_activeBaseStepIntegrand
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (omega : Ω) :
    activeDisplacementIntegrand attempt k omega =
      activeBaseStepIntegrand attempt k omega := by
  by_cases hk : k < K
  · rw [activeDisplacementIntegrand, dite_eq_left hk,
      activeBaseStepIntegrand, dite_eq_left hk]
    rfl
  · rw [activeDisplacementIntegrand, dite_eq_right hk,
      activeBaseStepIntegrand, dite_eq_right hk]

/-- A uniform bound by params.delta on the base-step norm at the given
in-horizon index gives integrability of its zero-padded square. -/
theorem integrable_activeBaseStepIntegrand_of_bound
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ)
    (hbound : ∀ (hk : k < K) (omega : Ω),
      ‖attempt.baseStep ⟨k, hk⟩ omega‖ ≤ params.delta) :
    Integrable (activeBaseStepIntegrand attempt k) P := by
  have hmajorant (omega : Ω) :
      ‖activeBaseStepIntegrand attempt k omega‖ ≤ (params.delta : ℝ) ^ 2 := by
    by_cases hk : k < K
    · have hsquare := (sq_le_sq₀ (norm_nonneg _)
          (NNReal.coe_nonneg params.delta)).2 (hbound hk omega)
      simpa only [activeBaseStepIntegrand, dite_eq_left hk,
        Real.norm_of_nonneg (sq_nonneg _)] using hsquare
    · simp only [activeBaseStepIntegrand, dite_eq_right hk, norm_zero]
      exact sq_nonneg _
  exact Integrable.mono' (integrable_const _)
    (measurable_activeBaseStepIntegrand attempt k).aestronglyMeasurable
    (ae_of_all P hmajorant)

/-- A uniform bound by params.delta on the base-step norm at the given
in-horizon index gives integrability of the zero-padded displacement square. -/
theorem integrable_activeDisplacementIntegrand_of_bound
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ)
    (hbound : ∀ (hk : k < K) (omega : Ω),
      ‖attempt.baseStep ⟨k, hk⟩ omega‖ ≤ params.delta) :
    Integrable (activeDisplacementIntegrand attempt k) P := by
  have hstep := integrable_activeBaseStepIntegrand_of_bound attempt k hbound
  rw [funext fun omega ↦
    activeDisplacementIntegrand_eq_activeBaseStepIntegrand attempt k omega]
  exact hstep

/-- The mean-square raw estimator error at a finite
stopped transition is the integral of the actual raw-error observable. -/
@[expose] noncomputable def activeRawGradientErrorMeanSquare
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) : ℝ :=
  ∫ omega, activeRawGradientErrorIntegrand attempt k omega ∂P

/-- The mean-square clipped estimator error at a finite
stopped transition is the integral of the actual clipped-error observable. -/
@[expose] noncomputable def activeGradientErrorMeanSquare
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) : ℝ :=
  ∫ omega, activeGradientErrorIntegrand attempt k omega ∂P

/-- The mean-square displacement at a finite stopped
transition is the integral of the actual stopped displacement observable. -/
@[expose] noncomputable def activeDisplacementMeanSquare
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) : ℝ :=
  ∫ omega, activeDisplacementIntegrand attempt k omega ∂P

/-- The mean-square base-step energy at a finite
stopped transition is the integral of the actual stopped base-step observable. -/
@[expose] noncomputable def activeBaseStepMeanSquare
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) : ℝ :=
  ∫ omega, activeBaseStepIntegrand attempt k omega ∂P

/-- The accumulated clipped estimator energy of a
finite stopped attempt. -/
@[expose] noncomputable def stoppedGradientErrorEnergy
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) : ℝ :=
  ∑ k ∈ Finset.range K, activeGradientErrorMeanSquare attempt k

/-- The accumulated base-step energy of a finite
stopped attempt. -/
@[expose] noncomputable def stoppedBaseStepEnergy
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) : ℝ :=
  ∑ k ∈ Finset.range K, activeBaseStepMeanSquare attempt k

/-- The accumulated displacement energy of a finite
stopped attempt. -/
@[expose] noncomputable def stoppedDisplacementEnergy
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) : ℝ :=
  ∑ k ∈ Finset.range K, activeDisplacementMeanSquare attempt k

/-- The actual stopped clipped-error moment is bounded
by the actual stopped raw-error moment whenever the latter is integrable. -/
theorem activeGradientErrorMeanSquare_le_raw
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ)
    (hraw : Integrable (activeRawGradientErrorIntegrand attempt k) P) :
    activeGradientErrorMeanSquare attempt k ≤
      activeRawGradientErrorMeanSquare attempt k := by
  unfold activeGradientErrorMeanSquare activeRawGradientErrorMeanSquare
  exact integral_mono (integrable_activeGradientErrorIntegrand attempt k) hraw
    (activeGradientErrorIntegrand_le_activeRawGradientErrorIntegrand attempt k)

/-- The displacement and base-step moments are equal
because the base stopped observable is defined as the endpoint displacement. -/
theorem activeDisplacementMeanSquare_eq_activeBaseStepMeanSquare
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) :
    activeDisplacementMeanSquare attempt k =
      activeBaseStepMeanSquare attempt k := by
  unfold activeDisplacementMeanSquare activeBaseStepMeanSquare
  apply congrArg (fun g : Ω → ℝ ↦ ∫ omega, g omega ∂P)
  funext omega
  exact activeDisplacementIntegrand_eq_activeBaseStepIntegrand attempt k omega

/-- Every finite displacement moment is nonnegative. -/
theorem activeDisplacementMeanSquare_nonneg
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) :
    0 ≤ activeDisplacementMeanSquare attempt k := by
  unfold activeDisplacementMeanSquare
  exact integral_nonneg fun omega ↦
    activeDisplacementIntegrand_nonneg attempt k omega

/-! These finite sums are the random variables used by the exit argument.  They
    contain only the actual stopped observables; inactive summands are zero by
    definition. -/

/-- The pathwise clipped-estimator error energy of a finite stopped base attempt
sums its active squared-error observables through the horizon. -/
@[expose] noncomputable def pathwiseGradientErrorEnergy
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (omega : Ω) : ℝ :=
  ∑ k ∈ Finset.range K, activeGradientErrorIntegrand attempt k omega

/-- The pathwise base-step energy of a finite stopped base attempt sums its
active squared base-step observables through the horizon. -/
@[expose] noncomputable def pathwiseBaseStepEnergy
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (omega : Ω) : ℝ :=
  ∑ k ∈ Finset.range K, activeBaseStepIntegrand attempt k omega

/-- The finite pathwise clipped-estimator error energy is measurable. -/
theorem measurable_pathwiseGradientErrorEnergy
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) :
    Measurable (pathwiseGradientErrorEnergy attempt) := by
  unfold pathwiseGradientErrorEnergy
  exact Finset.measurable_sum _ fun k _hk ↦
    measurable_activeGradientErrorIntegrand attempt k

/-- The finite pathwise base-step energy is measurable. -/
theorem measurable_pathwiseBaseStepEnergy
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) :
    Measurable (pathwiseBaseStepEnergy attempt) := by
  unfold pathwiseBaseStepEnergy
  exact Finset.measurable_sum _ fun k _hk ↦
    measurable_activeBaseStepIntegrand attempt k

/-- The finite pathwise clipped-estimator error energy is integrable. -/
theorem integrable_pathwiseGradientErrorEnergy
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) :
    Integrable (pathwiseGradientErrorEnergy attempt) P := by
  unfold pathwiseGradientErrorEnergy
  exact integrable_finsetSum (Finset.range K) fun k _hk ↦
    integrable_activeGradientErrorIntegrand attempt k

/-- Integrating the finite pathwise clipped-estimator error energy recovers the
stopped estimator-error energy. -/
theorem integral_pathwiseGradientErrorEnergy
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) :
    (∫ omega, pathwiseGradientErrorEnergy attempt omega ∂P) =
      stoppedGradientErrorEnergy attempt := by
  unfold pathwiseGradientErrorEnergy stoppedGradientErrorEnergy
    activeGradientErrorMeanSquare
  rw [integral_finsetSum (Finset.range K)
    (fun k _hk ↦ integrable_activeGradientErrorIntegrand attempt k)]

/-- The finite pathwise clipped-estimator error energy is nonnegative at every sample. -/
theorem pathwiseGradientErrorEnergy_nonneg
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (omega : Ω) :
    0 ≤ pathwiseGradientErrorEnergy attempt omega := by
  unfold pathwiseGradientErrorEnergy
  exact Finset.sum_nonneg fun k _hk ↦
    activeGradientErrorIntegrand_nonneg attempt k omega

end LALM.FiniteStopped.StoppedAttemptAnalysis

end

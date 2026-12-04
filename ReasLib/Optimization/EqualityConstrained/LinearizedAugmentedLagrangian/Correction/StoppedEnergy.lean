module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedAttempt
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.LocalizedTransition
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Energy observables for finite stopped attempts

The squared clipped gradient error, squared base step, and squared
corrected displacement are measurable and integrable along a finite
stopped path. Each is zero on inactive transitions and outside the
horizon. Summing the squares along a sample path defines pathwise
energies whose expectations equal the corresponding sums of integrals.

The displacement energy is bounded by the base-step energy multiplied
by the square of the corrected displacement factor.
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

/-- A stopped attempt's active clipped-gradient error
square, with inactive and out-of-horizon indices assigned zero. -/
@[expose] noncomputable def activeGradientErrorIntegrand
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (ω : Ω) : ℝ :=
  if hk : k < K then
    Sum.elim (fun _ : Unit ↦ 0)
      (fun s : ActivePreBatchState h params X ↦
        ‖SPIDER.clip h.gradientBound
            (canonicalRawEstimateAt oracle Q B b k s.1
              (StoppedAttempt.batch attempt k ω)) -
          gradient f s.1.1‖ ^ 2)
      (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ ω)
  else 0

/-- The active base-step square of a stopped attempt. -/
@[expose] noncomputable def activeBaseStepIntegrand
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (ω : Ω) : ℝ :=
  if _hk : k < K then
    ‖StoppedAttempt.baseStep attempt k ω‖ ^ 2
  else 0

/-- The active corrected displacement square of a
stopped attempt. -/
@[expose] noncomputable def activeDisplacementIntegrand
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (ω : Ω) : ℝ :=
  if _hk : k < K then
    ‖StoppedAttempt.point attempt (k + 1) ω - StoppedAttempt.point attempt k ω‖ ^ 2
  else 0

/-- Every active clipped-gradient error integrand is
pointwise nonnegative. -/
theorem activeGradientErrorIntegrand_nonneg
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (omega : Ω) :
    0 ≤ activeGradientErrorIntegrand attempt k omega := by
  unfold activeGradientErrorIntegrand
  split
  · cases attempt.state _ omega with
    | inl u => simp
    | inr s => exact sq_nonneg _
  · exact le_rfl

/-- Every active base-step integrand is pointwise
nonnegative. -/
theorem activeBaseStepIntegrand_nonneg
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (omega : Ω) :
    0 ≤ activeBaseStepIntegrand attempt k omega := by
  unfold activeBaseStepIntegrand
  split
  · exact sq_nonneg _
  · exact le_rfl

/-- Every active corrected-displacement integrand is
pointwise nonnegative. -/
theorem activeDisplacementIntegrand_nonneg
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (omega : Ω) :
    0 ≤ activeDisplacementIntegrand attempt k omega := by
  unfold activeDisplacementIntegrand
  split
  · exact sq_nonneg _
  · exact le_rfl

/-- Every stopped clipped-gradient error integrand
is measurable, including the inactive and out-of-horizon zero branches. -/
theorem measurable_activeGradientErrorIntegrand
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) :
    Measurable (activeGradientErrorIntegrand attempt k) := by
  by_cases hk : k < K
  · let observable :
        LocalizedPreBatchState h params X × (ℕ → Ξ) → ℝ :=
      Sum.elim
          (fun _ : Unit × (ℕ → Ξ) ↦ 0)
          (fun z : ActivePreBatchState h params X × (ℕ → Ξ) ↦
            ‖canonicalClippedEstimateAt h oracle Q B b k
                (activeNumericalInput z) - gradient f z.1.1.1‖ ^ 2) ∘
        MeasurableEquiv.sumProdDistrib Unit (ActivePreBatchState h params X)
          (ℕ → Ξ)
    have hcurrent : Measurable (fun z :
        ActivePreBatchState h params X × (ℕ → Ξ) ↦ z.1.1.1) := by
      fun_prop
    have hgradient : Measurable (fun z :
        ActivePreBatchState h params X × (ℕ → Ξ) ↦
          gradient f z.1.1.1) := by
      have hgradientExtension : Measurable (fun z :
          ActivePreBatchState h params X × (ℕ → Ξ) ↦
            h.objectiveGradientExtension z.1.1.1) :=
        h.measurable_objectiveGradientExtension.comp hcurrent
      have hgradientEq :
          (fun z : ActivePreBatchState h params X × (ℕ → Ξ) ↦
              gradient f z.1.1.1) =
            fun z ↦ h.objectiveGradientExtension z.1.1.1 := by
        funext z
        exact (h.objectiveGradientExtension_eq
          (canonicalActivePoint_mem_region attempt.region_condition z)).symm
      rw [hgradientEq]
      exact hgradientExtension
    have hclipped : Measurable (fun z :
        ActivePreBatchState h params X × (ℕ → Ξ) ↦
          canonicalClippedEstimateAt h oracle Q B b k
            (activeNumericalInput z)) :=
      (measurable_canonicalClippedEstimateAt h oracle Q B b k).comp
        measurable_activeNumericalInput
    have hobservable : Measurable observable := by
      unfold observable
      exact (measurable_const.sumElim
        ((hclipped.sub hgradient).norm.pow_const 2)).comp
          (MeasurableEquiv.sumProdDistrib Unit
            (ActivePreBatchState h params X) (ℕ → Ξ)).measurable
    have hstateBatch : Measurable (fun omega ↦
        (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega,
          attempt.batch k omega)) :=
      (attempt.measurable_state ⟨k, Nat.lt_succ_of_lt hk⟩).prodMk
        (StoppedAttempt.measurable_batch attempt k)
    have heq : activeGradientErrorIntegrand attempt k =
        observable ∘ fun omega ↦
          (attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega,
            attempt.batch k omega) := by
      funext omega
      simp only [activeGradientErrorIntegrand, dite_eq_left hk, Function.comp_apply]
      cases hstate : attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega with
      | inl inactive =>
          unfold observable
          rfl
      | inr active =>
          unfold observable canonicalClippedEstimateAt activeNumericalInput
          rfl
    rw [heq]
    exact hobservable.comp hstateBatch
  · have heq : activeGradientErrorIntegrand attempt k =
        fun _ : Ω ↦ (0 : ℝ) := by
      funext omega
      unfold activeGradientErrorIntegrand
      rw [dite_eq_right hk]
    rw [heq]
    exact measurable_const

/-- Every stopped base-step square integrand is
measurable. -/
theorem measurable_activeBaseStepIntegrand
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) :
    Measurable (activeBaseStepIntegrand attempt k) := by
  by_cases hk : k < K
  · have heq : activeBaseStepIntegrand attempt k =
        fun omega ↦ ‖StoppedAttempt.baseStep attempt k omega‖ ^ 2 := by
      funext omega
      unfold activeBaseStepIntegrand
      rw [dite_eq_left hk]
    rw [heq]
    exact (StoppedAttempt.measurable_baseStep attempt k).norm.pow_const 2
  · have heq : activeBaseStepIntegrand attempt k =
        fun _ : Ω ↦ (0 : ℝ) := by
      funext omega
      unfold activeBaseStepIntegrand
      rw [dite_eq_right hk]
    rw [heq]
    exact measurable_const

/-- Every stopped corrected-displacement square
integrand is measurable. -/
theorem measurable_activeDisplacementIntegrand
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) :
    Measurable (activeDisplacementIntegrand attempt k) := by
  by_cases hk : k < K
  · have heq : activeDisplacementIntegrand attempt k = fun omega ↦
        ‖StoppedAttempt.point attempt (k + 1) omega -
          StoppedAttempt.point attempt k omega‖ ^ 2 := by
      funext omega
      unfold activeDisplacementIntegrand
      rw [dite_eq_left hk]
    rw [heq]
    exact (((StoppedAttempt.measurable_point attempt (k + 1)).sub
      (StoppedAttempt.measurable_point attempt k)).norm.pow_const 2)
  · have heq : activeDisplacementIntegrand attempt k =
        fun _ : Ω ↦ (0 : ℝ) := by
      funext omega
      unfold activeDisplacementIntegrand
      rw [dite_eq_right hk]
    rw [heq]
    exact measurable_const

/-- Every padded stopped base step is uniformly
bounded by the prescribed localization radius. -/
theorem norm_stoppedBaseStep_le
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (omega : Ω) :
    ‖StoppedAttempt.baseStep attempt k omega‖ ≤ params.delta := by
  unfold StoppedAttempt.baseStep
  split
  · cases attempt.state _ omega with
    | inl inactive => simp
    | inr active =>
        exact norm_canonicalActiveBaseStepAt_le attempt.region_condition k
          (active, attempt.batch k omega)
  · simp

/-- The squared padded base steps of a stopped
attempt have total pathwise energy at most `K * δ²`. -/
theorem sumActiveBaseStepIntegrand_le
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (omega : Ω) :
    (∑ k ∈ Finset.range K, activeBaseStepIntegrand attempt k omega) ≤
      (K : ℝ) * (params.delta : ℝ) ^ 2 := by
  have hterm (k : ℕ) (hk : k ∈ Finset.range K) :
      activeBaseStepIntegrand attempt k omega ≤ (params.delta : ℝ) ^ 2 := by
    have hklt : k < K := Finset.mem_range.mp hk
    unfold activeBaseStepIntegrand
    rw [dite_eq_left hklt]
    exact (sq_le_sq₀ (norm_nonneg _)
      (NNReal.coe_nonneg params.delta)).2
      (norm_stoppedBaseStep_le attempt k omega)
  calc
    (∑ k ∈ Finset.range K, activeBaseStepIntegrand attempt k omega) ≤
        ∑ k ∈ Finset.range K, (params.delta : ℝ) ^ 2 := by
      exact Finset.sum_le_sum fun k hk ↦ hterm k hk
    _ = (K : ℝ) * (params.delta : ℝ) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- On an active in-horizon state, the finite base
step integrand is the square of the canonical active step. -/
theorem activeBaseStepIntegrand_eq_canonical
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (omega : Ω) (hk : k < K)
    (a : ActivePreBatchState h params X)
    (ha : attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega = Sum.inr a) :
    activeBaseStepIntegrand attempt k omega =
      ‖canonicalActiveBaseStepAt h oracle params Q B b k
          (a, attempt.batch k omega)‖ ^ 2 := by
  rw [activeBaseStepIntegrand, dite_eq_left hk,
    StoppedAttempt.activeState_baseStep_eq_baseStep attempt k omega hk a ha]

/-- On an active in-horizon state, the finite
gradient-error integrand exposes the canonical clipped estimator and current
point. -/
theorem activeGradientErrorIntegrand_eq_canonical
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (omega : Ω) (hk : k < K)
    (a : ActivePreBatchState h params X)
    (ha : attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega = Sum.inr a) :
    activeGradientErrorIntegrand attempt k omega =
      ‖SPIDER.clip h.gradientBound
          (canonicalRawEstimateAt oracle Q B b k a.1
            (attempt.batch k omega)) - gradient f a.1.1‖ ^ 2 := by
  rw [activeGradientErrorIntegrand, dite_eq_left hk, ha]
  rfl

/-- Every in-horizon stopped corrected displacement
is uniformly bounded by the corrected displacement factor times `params.delta`. -/
theorem norm_stoppedPointDisplacement_le
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (omega : Ω) (hk : k < K) :
    ‖StoppedAttempt.point attempt (k + 1) omega -
        StoppedAttempt.point attempt k omega‖ ≤
      displacementFactor h params.delta * params.delta := by
  have hfactorNonneg : 0 ≤ displacementFactor h params.delta := by
    rw [displacementFactor_def]
    have hstepConstantNonneg : 0 ≤ stepConstant h := by
      rw [stepConstant_def]
      positivity
    exact add_nonneg (by norm_num)
      (mul_nonneg hstepConstantNonneg (NNReal.coe_nonneg params.delta))
  rw [StoppedAttempt.point, dite_eq_left hk]
  cases hstate : attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega with
  | inl inactive =>
      unfold StoppedAttempt.paddedPointTransition
      change ‖StoppedAttempt.point attempt k omega -
        StoppedAttempt.point attempt k omega‖ ≤
          displacementFactor h params.delta * params.delta
      rw [sub_self, norm_zero]
      exact mul_nonneg hfactorNonneg (NNReal.coe_nonneg params.delta)
  | inr active =>
      unfold StoppedAttempt.paddedPointTransition
      change ‖canonicalActiveNextPointAt h oracle params Q B b k
          (active, attempt.batch k omega) -
            StoppedAttempt.point attempt k omega‖ ≤
        displacementFactor h params.delta * params.delta
      have hcurrent := StoppedAttempt.activeState_current_eq_point attempt k omega
        (Nat.le_of_lt hk) active hstate
      rw [← hcurrent]
      have hadmissible := canonicalActiveBaseStepAt_isAdmissible
        (Q := Q) (B := B) (b := b) attempt.region_condition k
          (active, attempt.batch k omega)
      have hstep := norm_canonicalActiveBaseStepAt_le
        (Q := Q) (B := B) (b := b) attempt.region_condition k
          (active, attempt.batch k omega)
      have hdisplacement := displacement_le h params.delta active.1.1
        (canonicalActiveBaseStepAt h oracle params Q B b k
          (active, attempt.batch k omega)) hadmissible hstep
      exact hdisplacement.trans
        (mul_le_mul_of_nonneg_left hstep hfactorNonneg)

/-- The clipped-gradient error square of an arbitrary finite
stopped attempt is automatically integrable. -/
theorem integrable_activeGradientErrorIntegrand
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) :
    Integrable (activeGradientErrorIntegrand attempt k) P := by
  have hbound (omega : Ω) :
      ‖activeGradientErrorIntegrand attempt k omega‖ ≤
        (2 * (h.gradientBound : ℝ)) ^ 2 := by
    unfold activeGradientErrorIntegrand
    split
    · cases hstate : attempt.state _ omega with
      | inl inactive => simp
      | inr active =>
          have hx := canonicalActivePoint_mem_region attempt.region_condition
            (active, attempt.batch k omega)
          have hclipped :
              ‖SPIDER.clip h.gradientBound
                (canonicalRawEstimateAt oracle Q B b k active.1
                  (attempt.batch k omega))‖ ≤ h.gradientBound :=
            SPIDER.norm_clip_le h.gradientBound _
          have hgradient : ‖gradient f active.1.1‖ ≤ h.gradientBound :=
            h.norm_gradient_le active.1.1 hx
          have herror :
              ‖SPIDER.clip h.gradientBound
                  (canonicalRawEstimateAt oracle Q B b k active.1
                    (attempt.batch k omega)) - gradient f active.1.1‖ ≤
                2 * (h.gradientBound : ℝ) := by
            calc
              _ ≤ ‖SPIDER.clip h.gradientBound
                    (canonicalRawEstimateAt oracle Q B b k active.1
                      (attempt.batch k omega))‖ +
                    ‖gradient f active.1.1‖ := norm_sub_le _ _
              _ ≤ 2 * (h.gradientBound : ℝ) := by linarith
          have hrightNonneg : 0 ≤ 2 * (h.gradientBound : ℝ) := by
            positivity
          have hsquare :=
            (sq_le_sq₀ (norm_nonneg _) hrightNonneg).2 herror
          simpa only [Sum.elim_inr,
            Real.norm_of_nonneg (sq_nonneg _)] using hsquare
    · simpa only [norm_zero] using
        (sq_nonneg (2 * (h.gradientBound : ℝ)))
  exact Integrable.mono' (integrable_const _)
    (measurable_activeGradientErrorIntegrand attempt k).aestronglyMeasurable
    (ae_of_all P hbound)

/-- The base-step square of an arbitrary finite stopped attempt
is automatically integrable. -/
theorem integrable_activeBaseStepIntegrand
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) :
    Integrable (activeBaseStepIntegrand attempt k) P := by
  have hbound (omega : Ω) :
      ‖activeBaseStepIntegrand attempt k omega‖ ≤
        (params.delta : ℝ) ^ 2 := by
    unfold activeBaseStepIntegrand
    split
    · have hsquare := (sq_le_sq₀ (norm_nonneg _)
          (NNReal.coe_nonneg params.delta)).2
        (norm_stoppedBaseStep_le attempt k omega)
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hsquare
    · simpa only [norm_zero] using sq_nonneg (params.delta : ℝ)
  exact Integrable.mono' (integrable_const _)
    (measurable_activeBaseStepIntegrand attempt k).aestronglyMeasurable
    (ae_of_all P hbound)

/-- The corrected-displacement square of an arbitrary finite
stopped attempt is automatically integrable. -/
theorem integrable_activeDisplacementIntegrand
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) :
    Integrable (activeDisplacementIntegrand attempt k) P := by
  have hfactorNonneg : 0 ≤ displacementFactor h params.delta := by
    rw [displacementFactor_def]
    have hstepConstantNonneg : 0 ≤ stepConstant h := by
      rw [stepConstant_def]
      positivity
    exact add_nonneg (by norm_num)
      (mul_nonneg hstepConstantNonneg (NNReal.coe_nonneg params.delta))
  have hrightNonneg :
      0 ≤ displacementFactor h params.delta * (params.delta : ℝ) :=
    mul_nonneg hfactorNonneg (NNReal.coe_nonneg params.delta)
  have hbound (omega : Ω) :
      ‖activeDisplacementIntegrand attempt k omega‖ ≤
        (displacementFactor h params.delta * (params.delta : ℝ)) ^ 2 := by
    unfold activeDisplacementIntegrand
    split
    · have hsquare := (sq_le_sq₀ (norm_nonneg _) hrightNonneg).2
        (norm_stoppedPointDisplacement_le attempt k omega ‹k < K›)
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hsquare
    · simpa only [norm_zero] using sq_nonneg
        (displacementFactor h params.delta * (params.delta : ℝ))
  exact Integrable.mono' (integrable_const _)
    (measurable_activeDisplacementIntegrand attempt k).aestronglyMeasurable
    (ae_of_all P hbound)

/-- Stopped estimator-error energy as a finite sum of
active integrals. -/
@[expose] noncomputable def stoppedGradientErrorEnergy
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) : ℝ :=
  ∑ k ∈ Finset.range K, ∫ ω, activeGradientErrorIntegrand attempt k ω ∂P

/-- Stopped base-step energy as a finite sum of active
integrals. -/
@[expose] noncomputable def stoppedBaseStepEnergy
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) : ℝ :=
  ∑ k ∈ Finset.range K, ∫ ω, activeBaseStepIntegrand attempt k ω ∂P

/-- Stopped displacement energy as a finite sum of
active integrals. -/
@[expose] noncomputable def stoppedDisplacementEnergy
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) : ℝ :=
  ∑ k ∈ Finset.range K, ∫ ω, activeDisplacementIntegrand attempt k ω ∂P

/-! These finite sums retain the energy of each sample path. Their measurability
allows the pathwise energy to be used in Markov's inequality. -/

/-- The pathwise clipped-gradient error energy of a
finite stopped attempt. -/
@[expose] noncomputable def pathwiseGradientErrorEnergy
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range K, activeGradientErrorIntegrand attempt k ω

/-- The pathwise active base-step energy of a finite
stopped attempt. -/
@[expose] noncomputable def pathwiseBaseStepEnergy
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range K, activeBaseStepIntegrand attempt k ω

/-- The pathwise corrected-displacement energy of a
finite stopped attempt. -/
@[expose] noncomputable def pathwiseDisplacementEnergy
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range K, activeDisplacementIntegrand attempt k ω

/-- The finite pathwise clipped-gradient error energy is
measurable. -/
theorem measurable_pathwiseGradientErrorEnergy
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) :
    Measurable (pathwiseGradientErrorEnergy attempt) := by
  unfold pathwiseGradientErrorEnergy
  exact Finset.measurable_sum _ fun k _hk ↦
    measurable_activeGradientErrorIntegrand attempt k

/-- The finite pathwise base-step energy is
measurable. -/
theorem measurable_pathwiseBaseStepEnergy
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) :
    Measurable (pathwiseBaseStepEnergy attempt) := by
  unfold pathwiseBaseStepEnergy
  exact Finset.measurable_sum _ fun k _hk ↦
    measurable_activeBaseStepIntegrand attempt k

/-- The finite pathwise displacement energy is
measurable. -/
theorem measurable_pathwiseDisplacementEnergy
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) :
    Measurable (pathwiseDisplacementEnergy attempt) := by
  unfold pathwiseDisplacementEnergy
  exact Finset.measurable_sum _ fun k _hk ↦
    measurable_activeDisplacementIntegrand attempt k

/-- The finite pathwise clipped-gradient error energy is
integrable. -/
theorem integrable_pathwiseGradientErrorEnergy
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) :
    Integrable (pathwiseGradientErrorEnergy attempt) P := by
  unfold pathwiseGradientErrorEnergy
  exact integrable_finsetSum (Finset.range K) fun k _hk ↦
    integrable_activeGradientErrorIntegrand attempt k

/-- The finite pathwise base-step energy is
integrable. -/
theorem integrable_pathwiseBaseStepEnergy
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) :
    Integrable (pathwiseBaseStepEnergy attempt) P := by
  unfold pathwiseBaseStepEnergy
  exact integrable_finsetSum (Finset.range K) fun k _hk ↦
    integrable_activeBaseStepIntegrand attempt k

/-- The finite pathwise displacement energy is
integrable. -/
theorem integrable_pathwiseDisplacementEnergy
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) :
    Integrable (pathwiseDisplacementEnergy attempt) P := by
  unfold pathwiseDisplacementEnergy
  exact integrable_finsetSum (Finset.range K) fun k _hk ↦
    integrable_activeDisplacementIntegrand attempt k

/-- The integral of the pathwise clipped-gradient error energy equals the stopped
clipped-gradient error energy. -/
theorem integral_pathwiseGradientErrorEnergy
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) :
    (∫ ω, pathwiseGradientErrorEnergy attempt ω ∂P) =
      stoppedGradientErrorEnergy attempt := by
  unfold pathwiseGradientErrorEnergy stoppedGradientErrorEnergy
  rw [integral_finsetSum (Finset.range K)
    (fun k _hk ↦ integrable_activeGradientErrorIntegrand attempt k)]

/-- The integral of the pathwise base-step energy equals the stopped base-step energy. -/
theorem integral_pathwiseBaseStepEnergy
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) :
    (∫ ω, pathwiseBaseStepEnergy attempt ω ∂P) =
      stoppedBaseStepEnergy attempt := by
  unfold pathwiseBaseStepEnergy stoppedBaseStepEnergy
  rw [integral_finsetSum (Finset.range K)
    (fun k _hk ↦ integrable_activeBaseStepIntegrand attempt k)]

/-- The integral of the pathwise corrected-displacement energy equals the stopped
corrected-displacement energy. -/
theorem integral_pathwiseDisplacementEnergy
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) :
    (∫ ω, pathwiseDisplacementEnergy attempt ω ∂P) =
      stoppedDisplacementEnergy attempt := by
  unfold pathwiseDisplacementEnergy stoppedDisplacementEnergy
  rw [integral_finsetSum (Finset.range K)
    (fun k _hk ↦ integrable_activeDisplacementIntegrand attempt k)]

/-- Stopped clipped-gradient error energy is
nonnegative. -/
theorem stoppedGradientErrorEnergy_nonneg
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) :
    0 ≤ stoppedGradientErrorEnergy attempt := by
  unfold stoppedGradientErrorEnergy
  exact Finset.sum_nonneg fun k _hk ↦
    integral_nonneg fun omega ↦ activeGradientErrorIntegrand_nonneg attempt k omega

/-- Stopped base-step energy is nonnegative. -/
theorem stoppedBaseStepEnergy_nonneg
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) :
    0 ≤ stoppedBaseStepEnergy attempt := by
  unfold stoppedBaseStepEnergy
  exact Finset.sum_nonneg fun k _hk ↦
    integral_nonneg fun omega ↦ activeBaseStepIntegrand_nonneg attempt k omega

/-- Stopped corrected-displacement energy is
nonnegative. -/
theorem stoppedDisplacementEnergy_nonneg
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) :
    0 ≤ stoppedDisplacementEnergy attempt := by
  unfold stoppedDisplacementEnergy
  exact Finset.sum_nonneg fun k _hk ↦
    integral_nonneg fun omega ↦ activeDisplacementIntegrand_nonneg attempt k omega

/-- Before the horizon, the norm of a stopped corrected displacement is bounded
by the displacement factor times the norm of the corresponding base step. -/
theorem norm_pointDisplacement_le_scaledBaseStep
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (omega : Ω) (hk : k < K) :
    ‖StoppedAttempt.point attempt (k + 1) omega -
        StoppedAttempt.point attempt k omega‖ ≤
      displacementFactor h params.delta *
        ‖StoppedAttempt.baseStep attempt k omega‖ := by
  have hfactorNonneg : 0 ≤ displacementFactor h params.delta := by
    rw [displacementFactor_def]
    have hstepConstantNonneg : 0 ≤ stepConstant h := by
      rw [stepConstant_def]
      positivity
    exact add_nonneg (by norm_num)
      (mul_nonneg hstepConstantNonneg (NNReal.coe_nonneg params.delta))
  rw [StoppedAttempt.point, dite_eq_left hk]
  cases hstate : attempt.state ⟨k, Nat.lt_succ_of_lt hk⟩ omega with
  | inl inactive =>
      unfold StoppedAttempt.paddedPointTransition
      change ‖StoppedAttempt.point attempt k omega -
        StoppedAttempt.point attempt k omega‖ ≤ _
      rw [sub_self, norm_zero]
      exact mul_nonneg hfactorNonneg (norm_nonneg _)
  | inr active =>
      unfold StoppedAttempt.paddedPointTransition
      change ‖canonicalActiveNextPointAt h oracle params Q B b k
          (active, attempt.batch k omega) - StoppedAttempt.point attempt k omega‖ ≤ _
      have hcurrent := StoppedAttempt.activeState_current_eq_point attempt k omega
        (Nat.le_of_lt hk) active hstate
      rw [← hcurrent]
      have hadmissible := canonicalActiveBaseStepAt_isAdmissible
        (Q := Q) (B := B) (b := b) attempt.region_condition k
          (active, attempt.batch k omega)
      have hstep := norm_canonicalActiveBaseStepAt_le
        (Q := Q) (B := B) (b := b) attempt.region_condition k
          (active, attempt.batch k omega)
      have hdisplacement := displacement_le h params.delta active.1.1
        (canonicalActiveBaseStepAt h oracle params Q B b k
          (active, attempt.batch k omega)) hadmissible hstep
      rw [StoppedAttempt.activeState_baseStep_eq_baseStep attempt k omega hk
        active hstate]
      exact hdisplacement

/-- The stopped corrected displacement square is bounded pointwise by the
base-step square times the squared displacement factor. -/
theorem activeDisplacementIntegrand_le_scaledBaseStepIntegrand
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (omega : Ω) :
    activeDisplacementIntegrand attempt k omega ≤
      displacementFactor h params.delta ^ 2 *
        activeBaseStepIntegrand attempt k omega := by
  by_cases hk : k < K
  · simp only [LALM.Correction.StoppedAttemptAnalysis.activeDisplacementIntegrand,
      LALM.Correction.StoppedAttemptAnalysis.activeBaseStepIntegrand, hk]
    have hnorm := norm_pointDisplacement_le_scaledBaseStep attempt k omega hk
    have hfactorNonneg : 0 ≤ displacementFactor h params.delta *
        ‖StoppedAttempt.baseStep attempt k omega‖ :=
      mul_nonneg (by
        rw [displacementFactor_def]
        have hstepConstantNonneg : 0 ≤ stepConstant h := by
          rw [stepConstant_def]
          positivity
        exact add_nonneg (by norm_num)
          (mul_nonneg hstepConstantNonneg (NNReal.coe_nonneg params.delta)))
        (norm_nonneg _)
    calc
      ‖StoppedAttempt.point attempt (k + 1) omega -
          StoppedAttempt.point attempt k omega‖ ^ 2 ≤
          (displacementFactor h params.delta *
            ‖StoppedAttempt.baseStep attempt k omega‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hfactorNonneg).2 hnorm
      _ = displacementFactor h params.delta ^ 2 *
          ‖StoppedAttempt.baseStep attempt k omega‖ ^ 2 := mul_pow _ _ _
  · simp only [LALM.Correction.StoppedAttemptAnalysis.activeDisplacementIntegrand,
      LALM.Correction.StoppedAttemptAnalysis.activeBaseStepIntegrand, hk]
    norm_num

/-- The finite stopped displacement energy is bounded by the base-step energy
times the squared displacement factor. -/
theorem stoppedDisplacementEnergy_le_scaledBaseStep
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) :
    stoppedDisplacementEnergy attempt ≤
      displacementFactor h params.delta ^ 2 * stoppedBaseStepEnergy attempt := by
  have hterm (k : ℕ) :
      (∫ omega, activeDisplacementIntegrand attempt k omega ∂P) ≤
        displacementFactor h params.delta ^ 2 *
          ∫ omega, activeBaseStepIntegrand attempt k omega ∂P := by
    calc
      (∫ omega, activeDisplacementIntegrand attempt k omega ∂P) ≤
          (∫ omega, displacementFactor h params.delta ^ 2 *
            activeBaseStepIntegrand attempt k omega ∂P) :=
        integral_mono
          (integrable_activeDisplacementIntegrand attempt k)
          ((integrable_activeBaseStepIntegrand attempt k).const_mul _)
          (activeDisplacementIntegrand_le_scaledBaseStepIntegrand attempt k)
      _ = displacementFactor h params.delta ^ 2 *
          ∫ omega, activeBaseStepIntegrand attempt k omega ∂P := by
        rw [integral_const_mul]
  change (∑ k ∈ Finset.range K,
      ∫ omega, activeDisplacementIntegrand attempt k omega ∂P) ≤
    displacementFactor h params.delta ^ 2 *
      (∑ k ∈ Finset.range K,
        ∫ omega, activeBaseStepIntegrand attempt k omega ∂P)
  calc
    (∑ k ∈ Finset.range K,
        ∫ omega, activeDisplacementIntegrand attempt k omega ∂P) ≤
      ∑ k ∈ Finset.range K,
        displacementFactor h params.delta ^ 2 *
          ∫ omega, activeBaseStepIntegrand attempt k omega ∂P := by
      exact Finset.sum_le_sum fun k _hk ↦ hterm k
    _ = displacementFactor h params.delta ^ 2 *
        ∑ k ∈ Finset.range K,
          ∫ omega, activeBaseStepIntegrand attempt k omega ∂P := by
      rw [Finset.mul_sum]

end StoppedAttemptAnalysis

end LALM.Correction

end

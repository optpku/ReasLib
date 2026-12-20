/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.RunConstruction
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticLocalization
public import ReasLib.Optimization.Algorithms.SPIDER
import Mathlib.Tactic.FunProp

/-!
# Absorbing transitions for the finite stopped method

The pre-batch state carries an activity flag, the current and preceding
primal points, the multiplier, and the preceding raw gradient estimate.
An active transition updates the SPIDER estimate, clips it, solves the
primal model, and updates the multiplier at the new point. It retains
the computed endpoint and clears the activity flag if that point leaves
the localization set. Inactive states are absorbing.

The transition is measurable for a measurable localization set, so
finite iteration makes each state a measurable function of its past
sample batches.
-/

public section

open MeasureTheory
open scoped BigOperators NNReal

namespace LALM.FiniteStopped

universe u

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : LALM.Parameters h x₀ multiplier₀}
variable {Q B b : ℕ+}

/-- A finite stopped state stores its activity flag,
current and previous primal points, multiplier, and preceding raw estimate. -/
abbrev PreBatchState (n m : ℕ) :=
  ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)

/-- A stopped numerical state is active exactly when
its activity coordinate is one. -/
abbrev activeState (state : PreBatchState n m) : Prop :=
  state.1 = 1

/-- The initialized base state is active and carries
the prescribed primal and multiplier data. -/
abbrev initialState
    (x₀ : EuclideanSpace ℝ (Fin n))
    (multiplier₀ : EuclideanSpace ℝ (Fin m)) : PreBatchState n m :=
  (1, x₀, x₀, multiplier₀, 0)

/-- One fresh batch determines the next base SPIDER
raw estimate from the finite pre-batch state. -/
noncomputable def rawEstimateAt
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (Q B b : ℕ+) (k : ℕ)
    (point previousPoint previousRaw : EuclideanSpace ℝ (Fin n))
    (batch : ℕ → Ξ) : EuclideanSpace ℝ (Fin n) :=
  if k % Q = 0 then
    (B : ℝ)⁻¹ • ∑ i ∈ Finset.range B,
      oracle.sampleGradient point (batch i)
  else
    previousRaw + (b : ℝ)⁻¹ • ∑ i ∈ Finset.range b,
      (oracle.sampleGradient point (batch i) -
        oracle.sampleGradient previousPoint (batch i))

/-- At a refresh index, the finite raw estimator is the
fresh `B`-sample average. -/
theorem rawEstimateAt_of_refresh
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (Q B b : ℕ+) (k : ℕ)
    (point previousPoint previousRaw : EuclideanSpace ℝ (Fin n))
    (batch : ℕ → Ξ) (hrefresh : k % Q = 0) :
    rawEstimateAt oracle Q B b k point previousPoint previousRaw batch =
      (B : ℝ)⁻¹ • ∑ i ∈ Finset.range B,
        oracle.sampleGradient point (batch i) := by
  rw [rawEstimateAt, ite_eq_left hrefresh]

/-- Away from refresh indices, the finite raw
estimator applies the same-sample SPIDER difference update. -/
theorem rawEstimateAt_of_not_refresh
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (Q B b : ℕ+) (k : ℕ)
    (point previousPoint previousRaw : EuclideanSpace ℝ (Fin n))
    (batch : ℕ → Ξ) (hrefresh : k % Q ≠ 0) :
    rawEstimateAt oracle Q B b k point previousPoint previousRaw batch =
      previousRaw + (b : ℝ)⁻¹ • ∑ i ∈ Finset.range b,
        (oracle.sampleGradient point (batch i) -
          oracle.sampleGradient previousPoint (batch i)) := by
  rw [rawEstimateAt, ite_eq_right hrefresh]

/-- The explicit finite raw-estimate update is
measurable in the numerical state and fresh batch. -/
theorem measurable_rawEstimateAt
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (Q B b : ℕ+) (k : ℕ) :
    Measurable (fun z : PreBatchState n m × (ℕ → Ξ) ↦
      rawEstimateAt oracle Q B b k z.1.2.1 z.1.2.2.1
        z.1.2.2.2.2 z.2) := by
  have hpoint : Measurable (fun z : PreBatchState n m × (ℕ → Ξ) ↦
      z.1.2.1) := by
    fun_prop
  have hpreviousPoint : Measurable (fun z : PreBatchState n m × (ℕ → Ξ) ↦
      z.1.2.2.1) := by
    fun_prop
  have hpreviousRaw : Measurable (fun z : PreBatchState n m × (ℕ → Ξ) ↦
      z.1.2.2.2.2) := by
    fun_prop
  have hsample (i : ℕ) : Measurable
      (fun z : PreBatchState n m × (ℕ → Ξ) ↦ z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  by_cases hrefresh : k % Q = 0
  · simp only [rawEstimateAt, ite_eq_left hrefresh]
    exact (Finset.measurable_sum (Finset.range B) fun i _ ↦
      oracle.measurable_sampleGradient.comp
        (hpoint.prodMk (hsample i))).const_smul ((B : ℝ)⁻¹)
  · simp only [rawEstimateAt, ite_eq_right hrefresh]
    exact hpreviousRaw.add
      ((Finset.measurable_sum (Finset.range b) fun i _ ↦
        (oracle.measurable_sampleGradient.comp
            (hpoint.prodMk (hsample i))).sub
          (oracle.measurable_sampleGradient.comp
            (hpreviousPoint.prodMk (hsample i)))).const_smul ((b : ℝ)⁻¹))

/-- The active branch computes the clipped gradient
estimate used by the base model. -/
@[expose] noncomputable def clippedEstimateAt
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (Q B b : ℕ+) (k : ℕ) (z : PreBatchState n m × (ℕ → Ξ)) :
    EuclideanSpace ℝ (Fin n) :=
  SPIDER.clip h.gradientBound
    (rawEstimateAt oracle Q B b k z.1.2.1 z.1.2.2.1 z.1.2.2.2.2 z.2)

/-- The finite clipped estimator is radial clipping of
the raw estimator stored by the SPIDER recursion. -/
theorem clippedEstimateAt_def
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (Q B b : ℕ+) (k : ℕ) (z : PreBatchState n m × (ℕ → Ξ)) :
    clippedEstimateAt h oracle Q B b k z =
      SPIDER.clip h.gradientBound
        (rawEstimateAt oracle Q B b k z.1.2.1 z.1.2.2.1 z.1.2.2.2.2 z.2) := by
  rfl

/-- The active clipped-estimate component is
measurable. -/
theorem measurable_clippedEstimateAt (k : ℕ) :
    Measurable (clippedEstimateAt h oracle Q B b k) := by
  unfold clippedEstimateAt
  exact (SPIDER.measurable_clip h.gradientBound).comp
    (measurable_rawEstimateAt oracle Q B b k)

/-- The canonical base model input groups the current
point, clipped estimate, and multiplier. -/
@[expose] noncomputable def modelInputAt
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (Q B b : ℕ+) (k : ℕ) (z : PreBatchState n m × (ℕ → Ξ)) :
    EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  (z.1.2.1, clippedEstimateAt h oracle Q B b k z, z.1.2.2.2.1)

/-- The grouped base model input is measurable. -/
theorem measurable_modelInputAt (k : ℕ) :
    Measurable (modelInputAt h oracle Q B b k) := by
  unfold modelInputAt
  have hpoint : Measurable (fun z : PreBatchState n m × (ℕ → Ξ) ↦
      z.1.2.1) := by
    fun_prop
  have hmultiplier : Measurable (fun z : PreBatchState n m × (ℕ → Ξ) ↦
      z.1.2.2.2.1) := by
    fun_prop
  exact hpoint.prodMk ((measurable_clippedEstimateAt k).prodMk hmultiplier)

/-- The active base step applies the locally regular
canonical solver to the finite model input. -/
@[expose] noncomputable def baseStepAt
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀) (Q B b : ℕ+) (k : ℕ) :
    PreBatchState n m × (ℕ → Ξ) → EuclideanSpace ℝ (Fin n) :=
  LALM.Run.modelStepExtension h params.rho params.beta ∘
    modelInputAt h oracle Q B b k

/-- The active canonical base step is measurable in
the finite state and fresh batch. -/
theorem measurable_baseStepAt (k : ℕ) :
    Measurable (baseStepAt h oracle params Q B b k) := by
  unfold baseStepAt
  exact (LALM.Run.measurable_modelStepExtension h params.rho params.beta
    params.spec.1.2.2.1 params.spec.1.2.1).comp (measurable_modelInputAt k)

/-- The active transition endpoint adds the base
model step to the current primal point. -/
noncomputable def nextPointAt
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀) (Q B b : ℕ+) (k : ℕ)
    (z : PreBatchState n m × (ℕ → Ξ)) : EuclideanSpace ℝ (Fin n) :=
  z.1.2.1 + baseStepAt h oracle params Q B b k z

/-- The active transition endpoint is measurable. -/
theorem measurable_nextPointAt (k : ℕ) :
    Measurable (nextPointAt h oracle params Q B b k) := by
  unfold nextPointAt
  have hpoint : Measurable (fun z : PreBatchState n m × (ℕ → Ξ) ↦
      z.1.2.1) := by
    fun_prop
  exact hpoint.add (measurable_baseStepAt k)

/-- The active dual update is evaluated at the newly
computed base transition endpoint. -/
noncomputable def nextMultiplierAt
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀) (Q B b : ℕ+) (k : ℕ)
    (z : PreBatchState n m × (ℕ → Ξ)) : EuclideanSpace ℝ (Fin m) :=
  z.1.2.2.2.1 + (params.rho : ℝ) •
    h.constraintExtension (nextPointAt h oracle params Q B b k z)

/-- The active base multiplier update is measurable. -/
theorem measurable_nextMultiplierAt (k : ℕ) :
    Measurable (nextMultiplierAt h oracle params Q B b k) := by
  unfold nextMultiplierAt
  have hmultiplier : Measurable (fun z : PreBatchState n m × (ℕ → Ξ) ↦
      z.1.2.2.2.1) := by
    fun_prop
  exact hmultiplier.add
    ((h.measurable_constraintExtension.comp
      (measurable_nextPointAt k)).const_smul (params.rho : ℝ))

/-- When a finite transition endpoint remains in the regularity
region, the zero-extension update agrees with the multiplier update using the
original constraint map. -/
theorem nextMultiplierAt_eq_actual_of_nextPoint_mem_region
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀) (Q B b : ℕ+) (k : ℕ)
    (z : PreBatchState n m × (ℕ → Ξ))
    (hnext : nextPointAt h oracle params Q B b k z ∈ h.region) :
    nextMultiplierAt h oracle params Q B b k z =
      z.1.2.2.2.1 + (params.rho : ℝ) •
        c (nextPointAt h oracle params Q B b k z) := by
  unfold nextMultiplierAt
  rw [h.constraintExtension_eq hnext]

/-- A current point in the localization set and a step bounded
by the buffer radius put the computed endpoint in the regularity region. -/
theorem nextPointAt_mem_region_of_mem_of_norm_baseStep_le
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀) (Q B b : ℕ+)
    (confidence : ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (h_region : LALM.StochasticRun.Localization.RegionCondition
      h oracle params confidence X)
    (k : ℕ) (z : PreBatchState n m × (ℕ → Ξ))
    (hx : z.1.2.1 ∈ X)
    (hstep : ‖baseStepAt h oracle params Q B b k z‖ ≤ params.delta) :
    nextPointAt h oracle params Q B b k z ∈ h.region := by
  apply h_region.thickening_subset
  apply Metric.mem_cthickening_of_dist_le
    (nextPointAt h oracle params Q B b k z) z.1.2.1 params.delta X hx
  rw [dist_eq_norm, nextPointAt, add_sub_cancel_left]
  exact hstep

/-- An active transition stores the computed endpoint
even when that endpoint is the first point outside the localization set. -/
noncomputable def activeTransition
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀) (Q B b : ℕ+)
    (X : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (z : PreBatchState n m × (ℕ → Ξ)) : PreBatchState n m :=
  let nextPoint := nextPointAt h oracle params Q B b k z
  let nextActive : ℝ :=
    @ite ℝ (nextPoint ∈ X) (Classical.propDecidable _) 1 0
  (nextActive, nextPoint, z.1.2.1,
    nextMultiplierAt h oracle params Q B b k z,
    rawEstimateAt oracle Q B b k z.1.2.1 z.1.2.2.1 z.1.2.2.2.2 z.2)

/-- The active base stopped transition is measurable
when localization membership is measurable. -/
theorem measurable_activeTransition
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X) (k : ℕ) :
    Measurable (activeTransition h oracle params Q B b X k) := by
  unfold activeTransition
  have hpoint : Measurable (fun z : PreBatchState n m × (ℕ → Ξ) ↦
      z.1.2.1) := by
    fun_prop
  have hraw := measurable_rawEstimateAt oracle Q B b k
  have hnextPoint := measurable_nextPointAt
    (h := h) (oracle := oracle) (params := params) (Q := Q) (B := B) (b := b) k
  have hnextMultiplier := measurable_nextMultiplierAt
    (h := h) (oracle := oracle) (params := params) (Q := Q) (B := B) (b := b) k
  have hnextActive : Measurable (fun z : PreBatchState n m × (ℕ → Ξ) ↦
      @ite ℝ (nextPointAt h oracle params Q B b k z ∈ X)
        (Classical.propDecidable _) 1 0) := by
    apply Measurable.ite
    · exact hX.preimage hnextPoint
    · exact measurable_const
    · exact measurable_const
  exact hnextActive.prodMk
    (hnextPoint.prodMk (hpoint.prodMk (hnextMultiplier.prodMk hraw)))

/-- One finite stopped base transition executes the numerical
update only while active and is the identity after the first exit. -/
noncomputable def transition
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀) (Q B b : ℕ+)
    (X : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (z : PreBatchState n m × (ℕ → Ξ)) : PreBatchState n m :=
  @ite (PreBatchState n m) (z.1.1 = 1) (Classical.propDecidable _)
    (activeTransition h oracle params Q B b X k z) z.1

/-- The absorbing finite base transition is measurable for a measurable
localization set. -/
theorem measurable_transition
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X) (k : ℕ) :
    Measurable (transition h oracle params Q B b X k) := by
  unfold transition
  apply Measurable.ite
  · exact (measurableSet_singleton (1 : ℝ)).preimage
      (measurable_fst.comp measurable_fst)
  · exact measurable_activeTransition X hX k
  · exact measurable_fst

/-- An inactive stopped state is unchanged by every
later transition. -/
theorem transition_of_inactive
    (X : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (z : PreBatchState n m × (ℕ → Ξ)) (hinactive : z.1.1 ≠ 1) :
    transition h oracle params Q B b X k z = z.1 := by
  simp only [transition, ite_eq_right hinactive]

/-- An active stopped state executes exactly the
base numerical transition, including a possible first-exit endpoint. -/
theorem transition_of_active
    (X : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (z : PreBatchState n m × (ℕ → Ξ)) (hactive : z.1.1 = 1) :
    transition h oracle params Q B b X k z =
      activeTransition h oracle params Q B b X k z := by
  simp only [transition, ite_eq_left hactive]

/-- After an active transition, activity is
equivalent to localization of the newly computed endpoint. -/
theorem activeTransition_isActive_iff
    (X : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (z : PreBatchState n m × (ℕ → Ξ)) :
    activeState (activeTransition h oracle params Q B b X k z) ↔
      nextPointAt h oracle params Q B b k z ∈ X := by
  classical
  unfold activeState activeTransition
  by_cases hmem : nextPointAt h oracle params Q B b k z ∈ X
  · simp [hmem]
  · simp only [ite_eq_right hmem, zero_ne_one, false_iff]
    exact hmem

/-- The active transition's stored endpoint differs
from its predecessor by exactly the computed base model step. -/
theorem activeTransition_point_displacement
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀) (Q B b : ℕ+)
    (X : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (z : PreBatchState n m × (ℕ → Ξ)) :
    (activeTransition h oracle params Q B b X k z).2.1 - z.1.2.1 =
      baseStepAt h oracle params Q B b k z := by
  unfold activeTransition
  dsimp
  exact add_sub_cancel_left _ _

/-- The active transition stores the endpoint
computed by `nextPointAt`. -/
theorem activeTransition_point
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀) (Q B b : ℕ+)
    (X : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (z : PreBatchState n m × (ℕ → Ξ)) :
    (activeTransition h oracle params Q B b X k z).2.1 =
      nextPointAt h oracle params Q B b k z := by
  unfold activeTransition
  rfl

/-- An active transition stores the predecessor point
as its previous-point component. -/
theorem activeTransition_previousPoint
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀) (Q B b : ℕ+)
    (X : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (z : PreBatchState n m × (ℕ → Ξ)) :
    (activeTransition h oracle params Q B b X k z).2.2.1 = z.1.2.1 := by
  unfold activeTransition
  rfl

/-- The active transition stores the dual update
computed by `nextMultiplierAt`. -/
theorem activeTransition_multiplier
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀) (Q B b : ℕ+)
    (X : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (z : PreBatchState n m × (ℕ → Ξ)) :
    (activeTransition h oracle params Q B b X k z).2.2.2.1 =
      nextMultiplierAt h oracle params Q B b k z := by
  unfold activeTransition
  rfl

/-- The active transition stores the raw estimator
computed from its predecessor state and fresh sample batch. -/
theorem activeTransition_rawEstimate
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀) (Q B b : ℕ+)
    (X : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (z : PreBatchState n m × (ℕ → Ξ)) :
    (activeTransition h oracle params Q B b X k z).2.2.2.2 =
      rawEstimateAt oracle Q B b k z.1.2.1 z.1.2.2.1 z.1.2.2.2.2 z.2 := by
  unfold activeTransition
  rfl

/-- The stopped base state at time `k` is generated from only
the `k` preceding sample batches. -/
noncomputable def state
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀) (Q B b : ℕ+)
    (X : Set (EuclideanSpace ℝ (Fin n))) :
    (k : ℕ) → (Fin k → ℕ → Ξ) → PreBatchState n m
  | 0, _ => initialState x₀ multiplier₀
  | k + 1, samples =>
      transition h oracle params Q B b X k
        (state h oracle params Q B b X k
          (fun t i ↦ samples t.castSucc i), samples (Fin.last k))

/-- The finite base stopped state starts from the
prescribed active initialization. -/
theorem state_zero
    (X : Set (EuclideanSpace ℝ (Fin n))) (samples : Fin 0 → ℕ → Ξ) :
    state h oracle params Q B b X 0 samples = initialState x₀ multiplier₀ := by
  rfl

/-- A successor finite state is one absorbing
transition from its preceding history and final fresh batch. -/
theorem state_succ
    (X : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (samples : Fin (k + 1) → ℕ → Ξ) :
    state h oracle params Q B b X (k + 1) samples =
      transition h oracle params Q B b X k
        (state h oracle params Q B b X k
          (fun t i ↦ samples t.castSucc i), samples (Fin.last k)) := by
  rfl

/-- Every finite base stopped state is measurable as
a function of its preceding sample history when the localization set is
measurable. -/
theorem measurable_state
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X) (k : ℕ) :
    Measurable (state h oracle params Q B b X k) := by
  induction k with
  | zero =>
      simpa only [state] using
        (measurable_const : Measurable (fun _ : Fin 0 → ℕ → Ξ ↦
          initialState x₀ multiplier₀))
  | succ k ih =>
      let restrictHistory : (Fin (k + 1) → ℕ → Ξ) → Fin k → ℕ → Ξ :=
        fun samples t i ↦ samples t.castSucc i
      have hrestrictHistory : Measurable restrictHistory := by
        apply Measurable.of_eval
        intro t
        apply Measurable.of_eval
        intro i
        exact (measurable_pi_apply i).comp (measurable_pi_apply t.castSucc)
      have hstate : Measurable (fun samples ↦
          state h oracle params Q B b X k (restrictHistory samples)) :=
        ih.comp hrestrictHistory
      have hbatch : Measurable (fun samples : Fin (k + 1) → ℕ → Ξ ↦
          samples (Fin.last k)) := measurable_pi_apply (Fin.last k)
      simpa only [state, restrictHistory, Function.comp_def] using
        (measurable_transition (h := h) (oracle := oracle) (params := params)
          (Q := Q) (B := B) (b := b) X hX k).comp (hstate.prodMk hbatch)

end LALM.FiniteStopped

end

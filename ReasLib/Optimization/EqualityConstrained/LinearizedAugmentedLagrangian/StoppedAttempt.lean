/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedTransition
public import ReasLib.Optimization.Algorithms.SPIDER.Schedule

/-!
# Finite stopped attempts for stochastic linearized augmented Lagrangian runs

A finite attempt stores the pre-batch states through a fixed horizon and has
an independent sample array with the oracle law. Each active transition
computes a model step and a multiplier update. The next state remains active
exactly when that transition starts active and its endpoint lies in the
localization set. After exit the state freezes and each further displacement
is zero.

Success is the measurable event that the terminal state is active. The module
also specializes the attempt to the SPIDER batch schedule for the horizon.
-/

public section

open MeasureTheory
open scoped BigOperators InnerProductSpace NNReal

namespace LALM.FiniteStopped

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

open LALM.StochasticRun.Localization

/-- A finite stopped base NR-LALM attempt carries only the
finite state prefix and a latent iid sample array.  Once its activity flag is
zero, the successor law is the identity, so no post-exit oracle call is part
of the construction. -/
structure StoppedAttempt
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x₀ : EuclideanSpace ℝ (Fin n))
    (multiplier₀ : EuclideanSpace ℝ (Fin m))
    (params : LALM.Parameters h x₀ multiplier₀) (Q B b : ℕ+)
    (confidence : ℝ) (K : ℕ)
    (X : Set (EuclideanSpace ℝ (Fin n))) where
  /-- The finite localization predicate is measurable. -/
  measurableSet_localization : MeasurableSet X
  /-- The prescribed initial point belongs to the localization set. -/
  initial_mem : x₀ ∈ X
  /-- The localization set supplies the local regularity buffer. -/
  region_condition : RegionCondition h oracle params confidence X
  /-- The latent iid oracle sample array. -/
  sample : ℕ → ℕ → Ω → Ξ
  /-- Every latent sample coordinate is measurable. -/
  measurable_sample (k i : ℕ) : Measurable (sample k i)
  /-- Every latent sample coordinate has the oracle law. -/
  hasLaw_sample (k i : ℕ) : ProbabilityTheory.HasLaw (sample k i) ν P
  /-- All latent sample coordinates are mutually independent. -/
  independent_sample :
    ProbabilityTheory.iIndepFun (fun ki : ℕ × ℕ ↦ sample ki.1 ki.2) P
  /-- The stopped state before every batch through the finite horizon. -/
  state : Fin (K + 1) → Ω → PreBatchState n m
  /-- Every finite stopped state is measurable. -/
  measurable_state (k : Fin (K + 1)) : Measurable (state k)
  /-- The pre-batch state is independent of its fresh sample row. -/
  independent_state_sample (k : Fin K) :
    ProbabilityTheory.IndepFun (state k.castSucc)
      (fun omega i ↦ sample k i omega) P
  /-- The finite state starts from the active initialized package. -/
  state_zero (omega : Ω) :
    state ⟨0, Nat.zero_lt_succ K⟩ omega = initialState x₀ multiplier₀
  /-- Every in-horizon successor is the absorbing stopped transition. -/
  state_succ (k : Fin K) (omega : Ω) :
    state k.succ omega =
      transition h oracle params Q B b X k.1
        (state k.castSucc omega, fun i ↦ sample k i omega)

namespace StoppedAttempt

variable {Q B b : ℕ+} {confidence : ℝ} {K : ℕ}
variable {X : Set (EuclideanSpace ℝ (Fin n))}

/-- The fresh row available at a finite attempt
iteration is the corresponding latent sample row. -/
@[expose] def batch
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) (omega : Ω) : ℕ → Ξ :=
  fun i ↦ attempt.sample k i omega

/-- Every finite attempt batch is measurable. -/
theorem measurable_batch
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : ℕ) : Measurable (attempt.batch k) := by
  apply Measurable.of_eval
  intro i
  exact attempt.measurable_sample k i

/-- The finite activity observable reads the stopped
state's activity coordinate. -/
@[expose] def activeAt
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin (K + 1)) (omega : Ω) : Prop :=
  (attempt.state k omega).1 = 1

/-- The finite primal observable is the current
coordinate of the stopped state. -/
@[expose] def point
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin (K + 1)) (omega : Ω) : EuclideanSpace ℝ (Fin n) :=
  (attempt.state k omega).2.1

/-- The finite multiplier observable is the current
dual coordinate of the stopped state. -/
@[expose] def multiplier
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin (K + 1)) (omega : Ω) : EuclideanSpace ℝ (Fin m) :=
  (attempt.state k omega).2.2.2.1

/-- One charged base step is the displacement
between two consecutive finite stopped states. -/
@[expose] def baseStep
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin K) (omega : Ω) : EuclideanSpace ℝ (Fin n) :=
  attempt.point k.succ omega - attempt.point k.castSucc omega

/-- Finite success means that the state remains active through
the charged horizon. -/
@[expose] def successEvent
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) :
    Set Ω :=
  {omega | attempt.activeAt (Fin.last K) omega}

/-- Each finite activity event is measurable. -/
theorem measurableSet_activeAt
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin (K + 1)) :
    MeasurableSet {omega | attempt.activeAt k omega} := by
  unfold activeAt
  exact (measurableSet_singleton (1 : ℝ)).preimage
    ((measurable_fst.comp (attempt.measurable_state k)))

/-- The finite success event is measurable. -/
theorem measurableSet_successEvent
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X) :
    MeasurableSet (attempt.successEvent) := by
  unfold successEvent
  exact attempt.measurableSet_activeAt (Fin.last K)

/-- The initial finite state is active. -/
theorem activeAt_zero
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (omega : Ω) :
    attempt.activeAt ⟨0, Nat.zero_lt_succ K⟩ omega := by
  unfold activeAt
  rw [attempt.state_zero]

/-- Activity at a successor is equivalent to
activity before the transition and membership of the newly computed endpoint. -/
theorem activeAt_succ_iff
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin K) (omega : Ω) :
    attempt.activeAt k.succ omega ↔
      attempt.activeAt k.castSucc omega ∧
        nextPointAt h oracle params Q B b k.1
          (attempt.state k.castSucc omega, attempt.batch k.1 omega) ∈ X := by
  have hstate := attempt.state_succ k omega
  let z : PreBatchState n m × (ℕ → Ξ) :=
    (attempt.state k.castSucc omega, attempt.batch k.1 omega)
  by_cases hprev : z.1.1 = 1
  · have htransition :
        attempt.state k.succ omega = activeTransition h oracle params Q B b X k.1 z := by
      rw [hstate]
      exact transition_of_active X k.1 z hprev
    have hpoint :
        nextPointAt h oracle params Q B b k.1 z =
          nextPointAt h oracle params Q B b k.1
            (attempt.state k.castSucc omega, attempt.batch k.1 omega) := by
      rfl
    change (attempt.state k.succ omega).1 = 1 ↔
      (attempt.state k.castSucc omega).1 = 1 ∧
        nextPointAt h oracle params Q B b k.1
          (attempt.state k.castSucc omega, attempt.batch k.1 omega) ∈ X
    rw [htransition]
    change (activeTransition h oracle params Q B b X k.1 z).1 = 1 ↔
      z.1.1 = 1 ∧ nextPointAt h oracle params Q B b k.1 z ∈ X
    have hiff := activeTransition_isActive_iff
      (h := h) (oracle := oracle) (params := params)
      (Q := Q) (B := B) (b := b) X k.1 z
    simpa [activeState, hprev] using hiff
  · have htransition : attempt.state k.succ omega = z.1 := by
      rw [hstate]
      exact transition_of_inactive X k.1 z hprev
    change (attempt.state k.succ omega).1 = 1 ↔
      (attempt.state k.castSucc omega).1 = 1 ∧
        nextPointAt h oracle params Q B b k.1
          (attempt.state k.castSucc omega, attempt.batch k.1 omega) ∈ X
    rw [htransition]
    change z.1.1 = 1 ↔ z.1.1 = 1 ∧
      nextPointAt h oracle params Q B b k.1 z ∈ X
    simp [hprev]

/-- An inactive state freezes the next point and
multiplier, and therefore charges a zero base step. -/
theorem frozen_successor_of_inactive
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin K) (omega : Ω) (hinactive : ¬ attempt.activeAt k.castSucc omega) :
    attempt.point k.succ omega = attempt.point k.castSucc omega ∧
      attempt.multiplier k.succ omega = attempt.multiplier k.castSucc omega ∧
      attempt.baseStep k omega = 0 := by
  have hstate := attempt.state_succ k omega
  let z : PreBatchState n m × (ℕ → Ξ) :=
    (attempt.state k.castSucc omega, attempt.batch k.1 omega)
  have hz : z.1.1 ≠ 1 := by
    simpa only [activeAt, z] using hinactive
  have htransition : attempt.state k.succ omega = z.1 := by
    rw [hstate]
    exact transition_of_inactive X k.1 z hz
  constructor
  · simp [point, htransition, z]
  constructor
  · simp [multiplier, htransition, z]
  · simp [baseStep, point, htransition, z]

/-- An active transition's base step is the model
step used to produce its endpoint. -/
theorem baseStep_eq_activeModelStep
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin K) (omega : Ω) (hactive : attempt.activeAt k.castSucc omega) :
    attempt.baseStep k omega =
      baseStepAt h oracle params Q B b k.1
        (attempt.state k.castSucc omega, attempt.batch k.1 omega) := by
  have hstate := attempt.state_succ k omega
  let z : PreBatchState n m × (ℕ → Ξ) :=
    (attempt.state k.castSucc omega, attempt.batch k.1 omega)
  have hz : z.1.1 = 1 := by
    simpa only [activeAt, z] using hactive
  have hbatch : (fun i ↦ attempt.sample k.1 i omega) = attempt.batch k.1 omega := by
    rfl
  rw [hbatch] at hstate
  unfold baseStep point
  rw [hstate, transition_of_active X k.1 z hz]
  exact activeTransition_point_displacement h oracle params Q B b X k.1 z

/-- An active successor stores the endpoint computed
by the finite base transition. -/
theorem point_succ_of_active
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin K) (omega : Ω) (hactive : attempt.activeAt k.castSucc omega) :
    attempt.point k.succ omega =
      nextPointAt h oracle params Q B b k.1
        (attempt.state k.castSucc omega, attempt.batch k.1 omega) := by
  have hstate := attempt.state_succ k omega
  let z : PreBatchState n m × (ℕ → Ξ) :=
    (attempt.state k.castSucc omega, attempt.batch k.1 omega)
  have hz : z.1.1 = 1 := by
    simpa only [activeAt, z] using hactive
  have hbatch : (fun i ↦ attempt.sample k.1 i omega) =
      attempt.batch k.1 omega := by
    rfl
  rw [hbatch] at hstate
  unfold point
  rw [hstate, transition_of_active X k.1 z hz]
  exact activeTransition_point h oracle params Q B b X k.1 z

/-- An active successor stores the dual update
computed by the finite base transition. -/
theorem multiplier_succ_of_active
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin K) (omega : Ω) (hactive : attempt.activeAt k.castSucc omega) :
    attempt.multiplier k.succ omega =
      nextMultiplierAt h oracle params Q B b k.1
        (attempt.state k.castSucc omega, attempt.batch k.1 omega) := by
  have hstate := attempt.state_succ k omega
  let z : PreBatchState n m × (ℕ → Ξ) :=
    (attempt.state k.castSucc omega, attempt.batch k.1 omega)
  have hz : z.1.1 = 1 := by
    simpa only [activeAt, z] using hactive
  have hbatch : (fun i ↦ attempt.sample k.1 i omega) =
      attempt.batch k.1 omega := by
    rfl
  rw [hbatch] at hstate
  unfold multiplier
  rw [hstate, transition_of_active X k.1 z hz]
  exact activeTransition_multiplier h oracle params Q B b X k.1 z

end StoppedAttempt

namespace StoppedAttemptAnalysis

variable {Q B b : ℕ+} {confidence : ℝ} {K : ℕ}
variable {X : Set (EuclideanSpace ℝ (Fin n))}

/-- The primal point is measurable at every state index through the terminal state. -/
theorem measurable_point
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin (K + 1)) : Measurable (attempt.point k) := by
  unfold StoppedAttempt.point
  exact measurable_fst.comp (measurable_snd.comp (attempt.measurable_state k))

/-- The stopped base step is measurable at every transition index. -/
theorem measurable_baseStep
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin K) : Measurable (attempt.baseStep k) := by
  unfold StoppedAttempt.baseStep
  exact (measurable_point attempt k.succ).sub
    (measurable_point attempt k.castSucc)

/-- At every active state index through the terminal state, the stored primal
point belongs to the localization set. -/
theorem point_mem_of_active
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin (K + 1)) (omega : Ω) (hactive : attempt.activeAt k omega) :
    attempt.point k omega ∈ X := by
  have hkBound : k.1 ≤ K := Nat.le_of_lt_succ k.isLt
  by_cases hkzero : k.1 = 0
  · have hidx : k = ⟨0, Nat.zero_lt_succ K⟩ := by
      apply Fin.ext
      exact hkzero
    rw [hidx]
    unfold StoppedAttempt.point
    rw [attempt.state_zero]
    exact attempt.initial_mem
  · let j : Fin K := ⟨k.1 - 1, by omega⟩
    have hsucc : j.succ = k := by
      apply Fin.ext
      dsimp [j]
      omega
    have hsuccActive : attempt.activeAt j.succ omega := hsucc.symm ▸ hactive
    obtain ⟨hprev, hmem⟩ := (attempt.activeAt_succ_iff j omega).mp hsuccActive
    rw [← hsucc, attempt.point_succ_of_active j omega hprev]
    exact hmem

/-- The localization buffer puts the stored primal point of every active state
in the regularity region. -/
theorem point_mem_region_of_active
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin (K + 1)) (omega : Ω) (hactive : attempt.activeAt k omega) :
    attempt.point k omega ∈ h.region :=
  attempt.region_condition.thickening_subset
    (Metric.self_subset_cthickening X
      (point_mem_of_active attempt k omega hactive))

/-- A transition from an active state stores the predecessor's current point
as the successor's previous-point component, even when the transition exits. -/
theorem successor_previousPoint_eq_of_active
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin K) (omega : Ω) (hactive : attempt.activeAt k.castSucc omega) :
    (attempt.state k.succ omega).2.2.1 =
      (attempt.state k.castSucc omega).2.1 := by
  have hstate := attempt.state_succ k omega
  let z : PreBatchState n m × (ℕ → Ξ) :=
    (attempt.state k.castSucc omega, attempt.batch k.1 omega)
  have hz : z.1.1 = 1 := by
    simpa only [StoppedAttempt.activeAt, z] using hactive
  have hbatch : (fun i ↦ attempt.sample k.1 i omega) =
      attempt.batch k.1 omega := by
    rfl
  rw [hbatch] at hstate
  rw [hstate, transition_of_active X k.1 z hz]
  simpa only [z] using
    (activeTransition_previousPoint h oracle params Q B b X k.1 z)

/-- A transition from an active state stores the raw estimate computed from
the predecessor state and fresh batch, even when the transition exits. -/
theorem successor_rawEstimate_eq_of_active
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b confidence K X)
    (k : Fin K) (omega : Ω) (hactive : attempt.activeAt k.castSucc omega) :
    (attempt.state k.succ omega).2.2.2.2 =
      rawEstimateAt oracle Q B b k.1
        (attempt.state k.castSucc omega).2.1
        (attempt.state k.castSucc omega).2.2.1
        (attempt.state k.castSucc omega).2.2.2.2
        (attempt.batch k.1 omega) := by
  have hstate := attempt.state_succ k omega
  let z : PreBatchState n m × (ℕ → Ξ) :=
    (attempt.state k.castSucc omega, attempt.batch k.1 omega)
  have hz : z.1.1 = 1 := by
    simpa only [StoppedAttempt.activeAt, z] using hactive
  have hbatch : (fun i ↦ attempt.sample k.1 i omega) =
      attempt.batch k.1 omega := by
    rfl
  rw [hbatch] at hstate
  rw [hstate, transition_of_active X k.1 z hz]
  simpa only [z] using
    (activeTransition_rawEstimate h oracle params Q B b X k.1 z)

/-- For every horizon, the base SPIDER schedule rounds the inner batch up so that
the product of the base error-step weight and the moment recursion coefficient is
at most one half. -/
lemma baseScheduleErrorStepCoefficient_le_half
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : LALM.Parameters h x₀ multiplier₀) (K : ℕ) :
    LALM.Base.errorStepConstant h params *
        ((SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2 /
          (SPIDER.roundedInnerBatchSize (LALM.Base.errorStepConstant h params)
            oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) : ℝ)) ≤
      (1 : ℝ) / 2 := by
  let b := SPIDER.roundedInnerBatchSize (LALM.Base.errorStepConstant h params)
    oracle.meanSquareLipschitz (SPIDER.refreshPeriod K)
  have hbatch :=
    (SPIDER.sufficientInnerBatchSize_iff (LALM.Base.errorStepConstant h params)
      oracle.meanSquareLipschitz (SPIDER.refreshPeriod K) b).mp
      (SPIDER.roundedInnerBatchSize_isSufficient (LALM.Base.errorStepConstant h params)
        oracle.meanSquareLipschitz (SPIDER.refreshPeriod K))
  have hb : 0 < (b : ℝ) := by positivity
  change LALM.Base.errorStepConstant h params *
    ((SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2 / (b : ℝ)) ≤ (1 : ℝ) / 2
  have hdivided :
      (2 * LALM.Base.errorStepConstant h params *
        (SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2) / (b : ℝ) ≤ 1 :=
    (div_le_iff₀ hb).2 (by simpa only [one_mul] using hbatch)
  calc
    LALM.Base.errorStepConstant h params *
        ((SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2 / (b : ℝ)) =
        ((2 * LALM.Base.errorStepConstant h params *
          (SPIDER.refreshPeriod K : ℝ) * oracle.meanSquareLipschitz ^ 2) / (b : ℝ)) / 2 := by
      ring
    _ ≤ (1 : ℝ) / 2 := div_le_div_of_nonneg_right hdivided (by norm_num)

end StoppedAttemptAnalysis

end LALM.FiniteStopped

namespace SPIDER

universe u v

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}

/-- The prescribed refresh and batch schedule specializes the
finite stopped base attempt at horizon `K`. -/
abbrev StoppedScheduledAttempt
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x₀ : EuclideanSpace ℝ (Fin n))
    (multiplier₀ : EuclideanSpace ℝ (Fin m))
    (params : LALM.Parameters h x₀ multiplier₀)
    (confidence : ℝ) (K : ℕ)
    (X : Set (EuclideanSpace ℝ (Fin n))) :=
  LALM.FiniteStopped.StoppedAttempt h oracle P x₀ multiplier₀ params
    (SPIDER.refreshPeriod K) (SPIDER.refreshBatchSize K)
    (SPIDER.roundedInnerBatchSize (LALM.Base.errorStepConstant h params)
      oracle.meanSquareLipschitz (SPIDER.refreshPeriod K)) confidence K X

end SPIDER

end

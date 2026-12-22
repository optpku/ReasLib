/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CanonicalRun
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedAttempt
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionStochasticSchedule

/-!
# Canonical stopped attempts for corrected LALM

The corrected stopped recursion on the iid oracle product space starts at the
prescribed active state and reads only the preceding sample rows before each batch.
For a measurable localization set, the finite states are measurable and each
pre-batch state is independent of the fresh row.

A measurable localization set containing the initial point and satisfying the
corrected region condition supports an absorbing attempt. The construction also
applies to the horizon-dependent SPIDER refresh period and batch sizes.
-/

public section

open MeasureTheory
open scoped NNReal

namespace LALM.Correction

open _root_.LALM.Correction.StochasticRun.Localization

universe u

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : Parameters h x₀ multiplier₀}
variable {Q B b : ℕ+} {confidence : ℝ}

namespace CanonicalStoppedAttempt

/-- The canonical stopped state applies the finite
localized recursion to the product sample history. -/
@[expose] noncomputable def state
    (X : Set (EuclideanSpace ℝ (Fin n))) (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) (K : ℕ)
    (k : Fin (K + 1)) (omega : CanonicalSampleSpace Ξ) :
    LocalizedPreBatchState h params X :=
  canonicalLocalizedPreBatchState h oracle params Q B b X initial_mem h_region
    k.1 (LALM.CanonicalRun.sampleHistory k.1 omega)

/-- Every finite canonical stopped state is
measurable. -/
theorem measurable_state
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) (K : ℕ)
    (k : Fin (K + 1)) :
    Measurable (state (Q := Q) (B := B) (b := b) X initial_mem h_region K k) := by
  exact (measurable_canonicalLocalizedPreBatchState (Q := Q) (B := B) (b := b)
    X hX initial_mem h_region k.1).comp (LALM.CanonicalRun.measurable_sampleHistory k.1)

/-- The canonical stopped state before iteration
`k` is independent of the fresh sample row at `k`. -/
theorem independent_state_sample
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) (K : ℕ)
    (k : Fin K) :
    ProbabilityTheory.IndepFun
      (state (Q := Q) (B := B) (b := b) X initial_mem h_region K k.castSucc)
      (fun omega i ↦ LALM.CanonicalRun.sample k.1 i omega)
      (canonicalProductMeasure ν) := by
  have hindependent : ProbabilityTheory.IndepFun
      (canonicalLocalizedPreBatchState h oracle params Q B b X initial_mem h_region
          k.1 ∘ LALM.CanonicalRun.sampleHistory k.1)
      (id ∘ LALM.CanonicalRun.sampleBatch k.1) (canonicalProductMeasure ν) :=
    (LALM.CanonicalRun.indepFun_sampleHistory_sampleBatch (Ξ := Ξ) (ν := ν) k.1).comp
      (measurable_canonicalLocalizedPreBatchState (Q := Q) (B := B) (b := b)
        X hX initial_mem h_region k.1)
      measurable_id
  change ProbabilityTheory.IndepFun
    (canonicalLocalizedPreBatchState h oracle params Q B b X initial_mem h_region
      k.1 ∘ LALM.CanonicalRun.sampleHistory k.1)
    (fun omega i ↦ LALM.CanonicalRun.sample k.1 i omega)
    (canonicalProductMeasure ν)
  have hbatchEq : (id ∘ LALM.CanonicalRun.sampleBatch (Ξ := Ξ) k.1) =
      (fun omega i ↦ LALM.CanonicalRun.sample k.1 i omega) := by
    funext omega i
    rfl
  rw [hbatchEq] at hindependent
  exact hindependent

/-- The canonical stopped state starts from the
active initialized package. -/
theorem state_zero
    (X : Set (EuclideanSpace ℝ (Fin n))) (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) (K : ℕ)
    (omega : CanonicalSampleSpace Ξ) :
    state (Q := Q) (B := B) (b := b) X initial_mem h_region K
        ⟨0, Nat.zero_lt_succ K⟩ omega =
      Sum.inr (initialActivePreBatchState initial_mem h_region) := by
  unfold state
  exact canonicalLocalizedPreBatchState_zero X initial_mem h_region _

/-- Every canonical stopped successor is the
absorbing localized transition from the preceding finite state. -/
theorem state_succ
    (X : Set (EuclideanSpace ℝ (Fin n))) (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) (K : ℕ)
    (k : Fin K) (omega : CanonicalSampleSpace Ξ) :
    state (Q := Q) (B := B) (b := b) X initial_mem h_region K k.succ omega =
      canonicalLocalizedTransition h oracle params Q B b X h_region k.1
        (state (Q := Q) (B := B) (b := b) X initial_mem h_region K
          k.castSucc omega, fun i ↦ LALM.CanonicalRun.sample k.1 i omega) := by
  have hhistory :
      (fun (t : Fin k.1) i ↦
        LALM.CanonicalRun.sampleHistory (k.1 + 1) omega t.castSucc i) =
        LALM.CanonicalRun.sampleHistory k.1 omega := by
    funext t i
    rfl
  have hbatch : LALM.CanonicalRun.sampleHistory (k.1 + 1) omega (Fin.last k.1) =
      LALM.CanonicalRun.sampleBatch k.1 omega := by
    funext i
    rfl
  change canonicalLocalizedPreBatchState h oracle params Q B b X initial_mem h_region
      (k.1 + 1) (LALM.CanonicalRun.sampleHistory (k.1 + 1) omega) =
    canonicalLocalizedTransition h oracle params Q B b X h_region k.1
      (canonicalLocalizedPreBatchState h oracle params Q B b X initial_mem h_region
        k.1 (LALM.CanonicalRun.sampleHistory k.1 omega), LALM.CanonicalRun.sampleBatch k.1 omega)
  rw [canonicalLocalizedPreBatchState_succ, hhistory, hbatch]

/-- The explicit finite absorbing stopped attempt on the
canonical product probability space. -/
@[expose] noncomputable def attempt
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) (K : ℕ) :
    StoppedAttempt h oracle (canonicalProductMeasure ν)
      x₀ multiplier₀ params Q B b confidence K X :=
  {
    measurableSet_localization := hX
    initial_mem := initial_mem
    region_condition := h_region
    sample := LALM.CanonicalRun.sample
    measurable_sample := LALM.CanonicalRun.measurable_sample
    hasLaw_sample := LALM.CanonicalRun.sample_hasLaw
    independent_sample := LALM.CanonicalRun.sample_iIndepFun
    state := state (Q := Q) (B := B) (b := b) X initial_mem h_region K
    measurable_state := measurable_state X hX initial_mem h_region K
    independent_state_sample := independent_state_sample X hX initial_mem h_region K
    state_zero := state_zero X initial_mem h_region K
    state_succ := state_succ X initial_mem h_region K
  }

/-- The explicit canonical stopped attempt reads the
canonical product coordinate array. -/
@[simp] theorem attempt_sample
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) (K : ℕ) :
    (attempt (Q := Q) (B := B) (b := b) X hX initial_mem h_region K).sample =
      LALM.CanonicalRun.sample := by
  rfl

/-- The state field of the explicit canonical stopped
attempt is the finite localized history recursion. -/
@[simp] theorem attempt_state
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) (K : ℕ) :
    (attempt (Q := Q) (B := B) (b := b) X hX initial_mem h_region K).state =
      state (Q := Q) (B := B) (b := b) X initial_mem h_region K := by
  rfl

/-- The canonical stopped state is the finite localized-history recursion
evaluated on the preceding sample coordinates. -/
theorem state_eq_canonicalLocalizedPreBatchState
    (X : Set (EuclideanSpace ℝ (Fin n))) (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) (K : ℕ)
    (k : Fin (K + 1)) (omega : CanonicalSampleSpace Ξ) :
    state (Q := Q) (B := B) (b := b) X initial_mem h_region K k omega =
      canonicalLocalizedPreBatchState h oracle params Q B b X initial_mem
        h_region k.1 (fun t i ↦ LALM.CanonicalRun.sample t.1 i omega) := by
  rfl

/-- The canonical product probability space supports a finite
absorbing stopped attempt under only the local region condition. -/
theorem nonempty
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) (K : ℕ) :
    Nonempty (StoppedAttempt h oracle (canonicalProductMeasure ν)
      x₀ multiplier₀ params Q B b confidence K X) := by
  exact ⟨attempt X hX initial_mem h_region K⟩

end CanonicalStoppedAttempt

end LALM.Correction

namespace SPIDER.Correction

universe u v

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}

/-- A stopped attempt with the prescribed horizon-dependent
SPIDER refresh period and batch sizes. -/
abbrev StoppedScheduledAttempt
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x₀ : EuclideanSpace ℝ (Fin n))
    (multiplier₀ : EuclideanSpace ℝ (Fin m))
    (params : LALM.Correction.Parameters h x₀ multiplier₀)
    (confidence : ℝ) (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) :=
  LALM.Correction.StoppedAttempt h oracle P x₀ multiplier₀ params
    (SPIDER.refreshPeriod K) (SPIDER.refreshBatchSize K)
    (innerBatchSize h oracle params K) confidence K X

end SPIDER.Correction

namespace LALM.Correction

open _root_.LALM.Correction.StochasticRun.Localization

universe u

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : Parameters h x₀ multiplier₀}

/-- The prescribed SPIDER schedule has a canonical finite
absorbing stopped attempt without a global smoothness assumption. -/
theorem canonicalStoppedScheduledAttempt_nonempty
    (confidence : ℝ) (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX : MeasurableSet X) (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) :
    Nonempty (SPIDER.Correction.StoppedScheduledAttempt h oracle
      (canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X) := by
  exact CanonicalStoppedAttempt.nonempty X hX initial_mem h_region K

end LALM.Correction

end

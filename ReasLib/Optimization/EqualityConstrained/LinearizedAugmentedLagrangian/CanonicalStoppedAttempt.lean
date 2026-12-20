/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CanonicalRun
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedAttempt

/-!
# Canonical finite stopped LALM attempts

On the iid oracle product space, the state before each batch is obtained by applying
the absorbing stopped recursion to the earlier sample rows. A measurable localization
set makes these states measurable, and the dependence on past rows gives independence
from the fresh batch.

A measurable localization set containing the initial point and satisfying the local
region condition yields a finite stopped attempt for arbitrary positive batch
parameters, including the prescribed SPIDER schedule.
-/

public section

open MeasureTheory
open scoped BigOperators InnerProductSpace NNReal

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
variable {confidence : ℝ}

open LALM.StochasticRun.Localization

namespace CanonicalStoppedAttempt

/-- The canonical finite stopped state evaluates the finite-history recursion on the preceding
coordinate rows of the canonical product sample. -/
@[expose] noncomputable def state
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ)
    (k : Fin (K + 1)) (omega : CanonicalSampleSpace Ξ) :
    PreBatchState n m :=
  LALM.FiniteStopped.state h oracle params Q B b X k.1
    (CanonicalRun.sampleHistory k.1 omega)

/-- For a measurable localization set, the canonical stopped state is measurable at every
finite index. -/
theorem measurable_state
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X) (K : ℕ)
    (k : Fin (K + 1)) :
    Measurable (state (h := h) (oracle := oracle) (params := params)
      (Q := Q) (B := B) (b := b) X K k) := by
  exact (LALM.FiniteStopped.measurable_state (h := h) (oracle := oracle)
    (params := params) (Q := Q) (B := B) (b := b) X hX k.1).comp
      (CanonicalRun.measurable_sampleHistory k.1)

/-- For a measurable localization set, the canonical stopped state before iteration `k` is
independent of the fresh coordinate row at `k`. -/
theorem independent_state_sample
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X) (K : ℕ)
    (k : Fin K) :
    ProbabilityTheory.IndepFun
      (state (h := h) (oracle := oracle) (params := params)
        (Q := Q) (B := B) (b := b) X K k.castSucc)
      (fun omega i ↦ CanonicalRun.sample k.1 i omega)
      (canonicalProductMeasure ν) := by
  have hindependent : ProbabilityTheory.IndepFun
      (LALM.FiniteStopped.state h oracle params Q B b X k.1 ∘
        CanonicalRun.sampleHistory k.1)
      (id ∘ CanonicalRun.sampleBatch k.1)
      (canonicalProductMeasure ν) :=
    (CanonicalRun.indepFun_sampleHistory_sampleBatch (Ξ := Ξ) (ν := ν) k.1).comp
      (LALM.FiniteStopped.measurable_state (h := h) (oracle := oracle)
        (params := params) (Q := Q) (B := B) (b := b) X hX k.1)
      measurable_id
  change ProbabilityTheory.IndepFun
    (LALM.FiniteStopped.state h oracle params Q B b X k.1 ∘
      CanonicalRun.sampleHistory k.1)
    (fun omega i ↦ CanonicalRun.sample k.1 i omega)
    (canonicalProductMeasure ν)
  have hbatchEq : (id ∘ CanonicalRun.sampleBatch (Ξ := Ξ) k.1) =
      (fun omega i ↦ CanonicalRun.sample k.1 i omega) := by
    funext omega i
    rfl
  rw [hbatchEq] at hindependent
  exact hindependent

/-- The canonical stopped state at index zero is the active state with the prescribed initial
primal point and multiplier. -/
theorem state_zero
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ)
    (omega : CanonicalSampleSpace Ξ) :
    state (h := h) (oracle := oracle) (params := params)
        (Q := Q) (B := B) (b := b) X K
        ⟨0, Nat.zero_lt_succ K⟩ omega = initialState x₀ multiplier₀ := by
  unfold state
  exact LALM.FiniteStopped.state_zero X _

/-- Every canonical successor is the absorbing finite transition applied to the preceding
stopped state and the fresh coordinate row. -/
theorem state_succ
    (X : Set (EuclideanSpace ℝ (Fin n))) (K : ℕ)
    (k : Fin K) (omega : CanonicalSampleSpace Ξ) :
    state (h := h) (oracle := oracle) (params := params)
        (Q := Q) (B := B) (b := b) X K k.succ omega =
      transition h oracle params Q B b X k.1
        (state (h := h) (oracle := oracle) (params := params)
          (Q := Q) (B := B) (b := b) X K k.castSucc omega,
          fun i ↦ CanonicalRun.sample k.1 i omega) := by
  have hhistory :
      (fun t : Fin k.1 ↦
        fun i ↦ CanonicalRun.sampleHistory (k.1 + 1) omega t.castSucc i) =
        CanonicalRun.sampleHistory k.1 omega := by
    funext t i
    rfl
  have hbatch : CanonicalRun.sampleHistory (k.1 + 1) omega (Fin.last k.1) =
      CanonicalRun.sampleBatch k.1 omega := by
    funext i
    rfl
  change LALM.FiniteStopped.state h oracle params Q B b X (k.1 + 1)
      (CanonicalRun.sampleHistory (k.1 + 1) omega) =
    transition h oracle params Q B b X k.1
      (LALM.FiniteStopped.state h oracle params Q B b X k.1
        (CanonicalRun.sampleHistory k.1 omega), CanonicalRun.sampleBatch k.1 omega)
  rw [LALM.FiniteStopped.state_succ, hhistory, hbatch]

/-- Constructs a finite absorbing stopped attempt on the canonical product probability space
with arbitrary positive batch parameters, given a measurable localization set containing
the initial point and satisfying the local region condition. -/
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
    sample := CanonicalRun.sample
    measurable_sample := CanonicalRun.measurable_sample
    hasLaw_sample := CanonicalRun.sample_hasLaw
    independent_sample := CanonicalRun.sample_iIndepFun
    state := state (h := h) (oracle := oracle) (params := params)
      (Q := Q) (B := B) (b := b) X K
    measurable_state := measurable_state X hX K
    independent_state_sample := independent_state_sample X hX K
    state_zero := state_zero X K
    state_succ := state_succ X K
  }

/-- The canonical stopped attempt uses the coordinate sample array exposed by
`CanonicalRun.sample`. -/
@[simp] theorem attempt_sample
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) (K : ℕ) :
    (attempt (h := h) (oracle := oracle) (params := params)
      (Q := Q) (B := B) (b := b) X hX initial_mem h_region K).sample =
      CanonicalRun.sample := by
  rfl

/-- The state of the canonical stopped attempt is the stopped recursion on its finite
coordinate history. -/
@[simp] theorem attempt_state
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) (K : ℕ) :
    (attempt (h := h) (oracle := oracle) (params := params)
      (Q := Q) (B := B) (b := b) X hX initial_mem h_region K).state =
      state (h := h) (oracle := oracle) (params := params)
        (Q := Q) (B := B) (b := b) X K := by
  rfl

/-- The canonical finite stopped attempt exists for arbitrary positive batch parameters when
the localization set is measurable, contains the initial point, and satisfies the local region
condition. No global `ContDiff c` assumption is needed. -/
theorem nonempty
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) (K : ℕ) :
    Nonempty (StoppedAttempt h oracle (canonicalProductMeasure ν)
      x₀ multiplier₀ params Q B b confidence K X) := by
  exact ⟨attempt X hX initial_mem h_region K⟩

end CanonicalStoppedAttempt

end LALM.FiniteStopped

namespace LALM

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

/-- The prescribed SPIDER schedule has a canonical finite stopped attempt on the iid product
space when the localization set is measurable, contains the initial point, and satisfies the
local region condition. No global smoothness assumption is needed. -/
theorem canonicalStoppedScheduledAttempt_nonempty
    (confidence : ℝ) (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX : MeasurableSet X) (initial_mem : x₀ ∈ X)
    (h_region : StochasticRun.Localization.RegionCondition
      h oracle params confidence X) :
    Nonempty (SPIDER.StoppedScheduledAttempt h oracle
      (canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X) := by
  exact LALM.FiniteStopped.CanonicalStoppedAttempt.nonempty
    X hX initial_mem h_region K

end LALM

end

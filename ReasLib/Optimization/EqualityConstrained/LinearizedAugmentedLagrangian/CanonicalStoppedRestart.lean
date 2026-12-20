/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.RestartMeasure
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedAttemptPullback
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CanonicalStoppedAttempt
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedRestart
import all ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedRestart
import ReasLib.Probability.Independence.MeasurePreserving

/-!
# Canonical stopped restarts of the base method

A restart block pairs the noise for a finite stopped run of the base
linearized augmented Lagrangian method with an independent uniform output
index. On the countable product of these blocks, each attempt is the
pullback of a single canonical attempt along its noise projection.

The joint selector and finite attempt records are measurable, mutually
independent across blocks, and have a common law. This construction gives
a canonical finite stopped safeguarded restart.
-/

public section

open MeasureTheory

namespace LALM.FiniteStopped

open LALM.Correction
  (CanonicalStoppedRestartBlock CanonicalStoppedRestartSampleSpace
    canonicalStoppedRestartBlockMeasure canonicalStoppedRestartMeasure)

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

namespace CanonicalStoppedRestart

open LALM.Correction.CanonicalStoppedRestart
  (block outputIndex noise measurePreserving_block outputIndex_hasLaw measurePreserving_noise)

variable {confidence : ℝ} {K : ℕ} {hK : 2 ≤ K}
variable {X : Set (EuclideanSpace ℝ (Fin n))}

/-- Pull a canonical finite stopped attempt back to
one restart coordinate. -/
@[expose] noncomputable def attempt
    (base : SPIDER.StoppedScheduledAttempt h oracle
      (LALM.canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X)
    (i : ℕ) :
    SPIDER.StoppedScheduledAttempt h oracle
      (canonicalStoppedRestartMeasure ν K hK) x₀ multiplier₀ params
      confidence K X :=
  StoppedAttempt.pullback base (noise (Ξ := Ξ) i)
    (measurePreserving_noise (Ξ := Ξ) (ν := ν) i)

/-- The finite observable of a coordinate attempt
depends only on that coordinate's noise array. -/
@[simp] theorem finiteObservable_attempt
    (base : SPIDER.StoppedScheduledAttempt h oracle
      (LALM.canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X)
    (i : ℕ) (omega : CanonicalStoppedRestartSampleSpace Ξ) :
    stoppedAttemptFiniteObservable (attempt (hK := hK) base i) omega =
      stoppedAttemptFiniteObservable base (noise (Ξ := Ξ) i omega) := by
  unfold attempt
  exact StoppedAttempt.finiteObservable_pullback base
    (noise (Ξ := Ξ) i)
    (measurePreserving_noise (Ξ := Ξ) (ν := ν) i) omega

/-- One block observable records its selector and
finite stopped-attempt record. -/
@[expose] noncomputable def blockObservable
    (base : SPIDER.StoppedScheduledAttempt h oracle
      (LALM.canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X)
    (z : CanonicalStoppedRestartBlock Ξ) :
    ℕ × LALM.Correction.stoppedAttemptFiniteObservableType Ξ n m K :=
  (z.1, stoppedAttemptFiniteObservable base z.2)

/-- The joint block observable is measurable. -/
theorem measurable_blockObservable
    (base : SPIDER.StoppedScheduledAttempt h oracle
      (LALM.canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X) :
    Measurable (blockObservable base) :=
  measurable_fst.prodMk
    ((measurable_stoppedAttemptFiniteObservable base).comp measurable_snd)

/-- The common joint law of a selector and its finite stopped
attempt is the pushforward of one canonical restart block. -/
@[expose] noncomputable def jointObservableMeasure
    (base : SPIDER.StoppedScheduledAttempt h oracle
      (LALM.canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X) :
    Measure (ℕ × LALM.Correction.stoppedAttemptFiniteObservableType Ξ n m K) :=
  (canonicalStoppedRestartBlockMeasure ν K hK).map (blockObservable base)

/-- One block observable has the common canonical
joint law. -/
theorem blockObservable_hasLaw
    (base : SPIDER.StoppedScheduledAttempt h oracle
      (LALM.canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X) :
    ProbabilityTheory.HasLaw (blockObservable base)
      (jointObservableMeasure (hK := hK) base)
      (canonicalStoppedRestartBlockMeasure ν K hK) := by
  exact ⟨(measurable_blockObservable base).aemeasurable, rfl⟩

/-- Within one block, the uniform selector is
independent of its finite stopped-attempt observable. -/
theorem block_outputIndex_indep_finiteObservable
    (base : SPIDER.StoppedScheduledAttempt h oracle
      (LALM.canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X) :
    ProbabilityTheory.IndepFun
      (fun z : CanonicalStoppedRestartBlock Ξ ↦ z.1)
      (fun z ↦ stoppedAttemptFiniteObservable base z.2)
      (canonicalStoppedRestartBlockMeasure ν K hK) :=
  ProbabilityTheory.indepFun_prod measurable_id
    (measurable_stoppedAttemptFiniteObservable base)

/-- Each canonical selector is independent of its coordinate
finite stopped attempt. -/
theorem outputIndex_indep_attempt
    (base : SPIDER.StoppedScheduledAttempt h oracle
      (LALM.canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X)
    (i : ℕ) :
    ProbabilityTheory.IndepFun (outputIndex (Ξ := Ξ) i)
      (fun omega ↦ stoppedAttemptFiniteObservable
        (attempt (hK := hK) base i) omega)
      (canonicalStoppedRestartMeasure ν K hK) := by
  have hSelector : AEMeasurable
      (fun z : CanonicalStoppedRestartBlock Ξ ↦ z.1)
      (canonicalStoppedRestartBlockMeasure ν K hK) :=
    measurable_fst.aemeasurable
  have hObservable : AEMeasurable
      (fun z : CanonicalStoppedRestartBlock Ξ ↦
        stoppedAttemptFiniteObservable base z.2)
      (canonicalStoppedRestartBlockMeasure ν K hK) :=
    ((measurable_stoppedAttemptFiniteObservable base).comp
      measurable_snd).aemeasurable
  have hPull := (block_outputIndex_indep_finiteObservable (hK := hK) base).comp_measurePreserving
    (measurePreserving_block (ν := ν) (K := K) (hK := hK) i) hSelector hObservable
  unfold outputIndex
  simpa only [block, noise, finiteObservable_attempt] using hPull

/-- The selector-and-attempt records are mutually independent
over all countably many canonical restart coordinates. -/
theorem independent_attempt
    (base : SPIDER.StoppedScheduledAttempt h oracle
      (LALM.canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X) :
    ProbabilityTheory.iIndepFun
      (fun i omega ↦ (outputIndex (Ξ := Ξ) i omega,
        stoppedAttemptFiniteObservable (attempt (hK := hK) base i) omega))
      (canonicalStoppedRestartMeasure ν K hK) := by
  have hBlock : ProbabilityTheory.iIndepFun
      (fun i (omega : CanonicalStoppedRestartSampleSpace Ξ) ↦ omega i)
      (canonicalStoppedRestartMeasure ν K hK) :=
    ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ canonicalStoppedRestartBlockMeasure ν K hK)
      (X := fun _ z ↦ z) (fun _ ↦ measurable_id)
  have hComposed := hBlock.comp (fun _ ↦ blockObservable base)
    (fun _ ↦ measurable_blockObservable base)
  simpa only [Function.comp_def, blockObservable, outputIndex, noise,
    finiteObservable_attempt] using hComposed

/-- Every canonical selector-and-attempt observable has the
same joint law, so the independent attempt family is identically distributed. -/
theorem jointObservable_hasLaw
    (base : SPIDER.StoppedScheduledAttempt h oracle
      (LALM.canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X)
    (i : ℕ) :
    ProbabilityTheory.HasLaw
      (fun omega ↦ (outputIndex (Ξ := Ξ) i omega,
        stoppedAttemptFiniteObservable (attempt (hK := hK) base i) omega))
      (jointObservableMeasure (hK := hK) base)
      (canonicalStoppedRestartMeasure ν K hK) := by
  have hBlockLaw : ProbabilityTheory.HasLaw (block (Ξ := Ξ) i)
      (canonicalStoppedRestartBlockMeasure ν K hK)
      (canonicalStoppedRestartMeasure ν K hK) :=
    (measurePreserving_block (Ξ := Ξ) (ν := ν) (K := K) (hK := hK) i).hasLaw
  have hLaw := (blockObservable_hasLaw (hK := hK) base).comp hBlockLaw
  simpa only [Function.comp_def, blockObservable, outputIndex, block, noise,
    finiteObservable_attempt] using hLaw

/-- Assemble a stopped restart by pulling the base attempt back along each noise
projection and pairing it with the uniform selector at that coordinate. -/
@[expose] noncomputable def ofStoppedAttempt
    (base : SPIDER.StoppedScheduledAttempt h oracle
      (LALM.canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X) :
    StoppedSafeguardedRestart (h := h) (oracle := oracle)
      (P := canonicalStoppedRestartMeasure ν K hK) (x₀ := x₀)
      (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X) :=
  StoppedSafeguardedRestart.ofAttempts
    (attempt (hK := hK) base)
    (outputIndex (Ξ := Ξ))
    (outputIndex_hasLaw (Ξ := Ξ) (ν := ν))
    (outputIndex_indep_attempt (hK := hK) base)
    (independent_attempt (hK := hK) base)

/-- The restart assembled from a base attempt uses its noise pullback at each coordinate. -/
@[simp] theorem ofStoppedAttempt_attempt
    (base : SPIDER.StoppedScheduledAttempt h oracle
      (LALM.canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X) :
    (ofStoppedAttempt (hK := hK) base).attempt = attempt (hK := hK) base := by
  rfl

/-- The restart assembled from a base attempt reads its selectors from the block coordinates. -/
@[simp] theorem ofStoppedAttempt_outputIndex
    (base : SPIDER.StoppedScheduledAttempt h oracle
      (LALM.canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X) :
    (ofStoppedAttempt (hK := hK) base).outputIndex = outputIndex (Ξ := Ξ) := by
  rfl

/-- One canonical finite stopped attempt induces a countable
independent safeguarded restart. -/
theorem safeguardedRestart_nonempty_of_stoppedAttempt
    (base : SPIDER.StoppedScheduledAttempt h oracle
      (LALM.canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X) :
    Nonempty (StoppedSafeguardedRestart (h := h) (oracle := oracle)
      (P := canonicalStoppedRestartMeasure ν K hK) (x₀ := x₀)
      (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X)) :=
  ⟨ofStoppedAttempt (hK := hK) base⟩

end CanonicalStoppedRestart

/-- The explicit countable product space supports an
independent finite stopped restart under the local region condition
on a measurable set containing the initial point. -/
theorem canonicalFiniteStoppedSafeguardedRestart_nonempty
    (confidence : ℝ) (K : ℕ) (hK : 2 ≤ K)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : LALM.StochasticRun.Localization.RegionCondition
      h oracle params confidence X) :
    Nonempty (StoppedSafeguardedRestart (h := h) (oracle := oracle)
      (P := canonicalStoppedRestartMeasure ν K hK) (x₀ := x₀)
      (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X)) := by
  exact CanonicalStoppedRestart.safeguardedRestart_nonempty_of_stoppedAttempt
    (CanonicalStoppedAttempt.attempt (Q := SPIDER.refreshPeriod K) (B := SPIDER.refreshBatchSize K)
      (b := SPIDER.roundedInnerBatchSize (LALM.Base.errorStepConstant h params)
        oracle.meanSquareLipschitz (SPIDER.refreshPeriod K))
      X hX initial_mem h_region K)

/-- Choose the canonical independent finite stopped restart on
the explicit selector-and-noise product space. -/
@[expose] noncomputable def canonicalFiniteStoppedSafeguardedRestart
    (confidence : ℝ) (K : ℕ) (hK : 2 ≤ K)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : LALM.StochasticRun.Localization.RegionCondition
      h oracle params confidence X) :
    StoppedSafeguardedRestart (h := h) (oracle := oracle)
      (P := canonicalStoppedRestartMeasure ν K hK) (x₀ := x₀)
      (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X) :=
  Classical.choice (canonicalFiniteStoppedSafeguardedRestart_nonempty
    confidence K hK X hX initial_mem h_region)

end LALM.FiniteStopped

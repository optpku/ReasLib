/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.HasLaw
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedAttemptPullback
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.CanonicalAttempt
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedRestart
import all ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedRestart
import ReasLib.Probability.Independence.MeasurePreserving

/-!
# Canonical stopped restarts of the corrected method

The countable product of restart blocks supplies each stopped corrected
attempt with its own oracle noise and an independent uniform output
index. Pulling back a single stopped scheduled attempt gives mutually
independent selector and finite attempt records with a common law.

A measurable localization set containing the initial point and satisfying
the local region condition yields a canonical safeguarded restart at the
corrected SPIDER schedule.
-/

/-!
# Product measure for canonical stopped restarts

One restart block pairs a uniform output index with a canonical
oracle-noise array under the product law. The probability measure for
countably many restart attempts is the countable product of this common
block law.

Projection onto any block preserves the block law. Its index has the
prescribed uniform law, and its noise projection preserves the canonical
oracle product measure.
-/

public section

open MeasureTheory

namespace LALM.Correction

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

/-- One canonical stopped-restart block consists of
a uniform selector and one complete canonical oracle-noise array. -/
abbrev CanonicalStoppedRestartBlock (Ξ : Type u) :=
  ℕ × CanonicalSampleSpace Ξ

/-- A canonical stopped-restart block has the product
law of the uniform selector on `Finset.Icc 1 (K - 1)` and the canonical oracle-noise array. -/
@[expose] noncomputable def canonicalStoppedRestartBlockMeasure
    (ν : Measure Ξ) (K : ℕ) (hK : 2 ≤ K) :
    Measure (CanonicalStoppedRestartBlock Ξ) :=
  StochasticRun.UniformOutput.measure K hK (LALM.canonicalProductMeasure ν)

/-- The canonical stopped-restart block law is a
probability measure. -/
instance canonicalStoppedRestartBlockMeasure.instIsProbabilityMeasure
    (K : ℕ) (hK : 2 ≤ K) :
    IsProbabilityMeasure (canonicalStoppedRestartBlockMeasure ν K hK) := by
  unfold canonicalStoppedRestartBlockMeasure
  infer_instance

/-- The canonical stopped-restart sample space has
one selector-and-noise block for every restart index. -/
abbrev CanonicalStoppedRestartSampleSpace (Ξ : Type u) :=
  ℕ → CanonicalStoppedRestartBlock Ξ

/-- The canonical stopped-restart law is the countable product
of the common selector-and-noise block law. -/
@[expose] noncomputable def canonicalStoppedRestartMeasure
    (ν : Measure Ξ) (K : ℕ) (hK : 2 ≤ K) :
    Measure (CanonicalStoppedRestartSampleSpace Ξ) :=
  Measure.infinitePi
    (fun _ : ℕ ↦ canonicalStoppedRestartBlockMeasure ν K hK)

/-- The canonical countable stopped-restart law is a
probability measure. -/
instance canonicalStoppedRestartMeasure.instIsProbabilityMeasure
    (K : ℕ) (hK : 2 ≤ K) :
    IsProbabilityMeasure (canonicalStoppedRestartMeasure ν K hK) := by
  unfold canonicalStoppedRestartMeasure
  infer_instance

namespace CanonicalStoppedRestart

variable {confidence : ℝ} {K : ℕ} {hK : 2 ≤ K}
variable {X : Set (EuclideanSpace ℝ (Fin n))}

/-- The selector-and-noise block at restart index `i`. -/
@[expose] def block (i : ℕ) (ω : CanonicalStoppedRestartSampleSpace Ξ) :
    CanonicalStoppedRestartBlock Ξ :=
  ω i

/-- The uniform output selector at restart index `i`. -/
@[expose] def outputIndex (i : ℕ) (ω : CanonicalStoppedRestartSampleSpace Ξ) : ℕ :=
  (ω i).1

/-- The canonical oracle-noise array at restart index `i`. -/
@[expose] def noise (i : ℕ) (ω : CanonicalStoppedRestartSampleSpace Ξ) :
    CanonicalSampleSpace Ξ :=
  (ω i).2

/-- Evaluation at one restart coordinate preserves
the common selector-and-noise block law. -/
theorem measurePreserving_block (i : ℕ) :
    MeasurePreserving (block (Ξ := Ξ) i)
      (canonicalStoppedRestartMeasure ν K hK)
      (canonicalStoppedRestartBlockMeasure ν K hK) := by
  exact measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ canonicalStoppedRestartBlockMeasure ν K hK) i

/-- Every canonical stopped-restart selector has the prescribed
uniform output-index law. -/
theorem outputIndex_hasLaw (i : ℕ) :
    ProbabilityTheory.HasLaw (outputIndex (Ξ := Ξ) i)
      (StochasticRun.UniformOutput.indexLaw K hK).toMeasure
      (canonicalStoppedRestartMeasure ν K hK) := by
  have hfst := StochasticRun.UniformOutput.index_hasLaw
    (ℙ := LALM.canonicalProductMeasure ν) K hK
  have hcomp := hfst.comp
    (measurePreserving_block (ν := ν) (K := K) (hK := hK) i).hasLaw
  unfold outputIndex
  simpa only [block, Function.comp_def] using hcomp

/-- The noise projection at one restart coordinate
preserves the canonical oracle product law. -/
theorem measurePreserving_noise (i : ℕ) :
    MeasurePreserving (noise (Ξ := Ξ) i)
      (canonicalStoppedRestartMeasure ν K hK) (canonicalProductMeasure ν) := by
  have hsnd : MeasurePreserving Prod.snd
      (canonicalStoppedRestartBlockMeasure ν K hK)
      (canonicalProductMeasure ν) := by
    exact measurePreserving_snd
  have hcomp := hsnd.comp (measurePreserving_block (ν := ν) (K := K) (hK := hK) i)
  unfold noise
  simpa only [block, Function.comp_def] using hcomp

/-- Lift one canonical stopped scheduled attempt to
restart coordinate `i` by feeding it only that coordinate's noise array. -/
@[expose] noncomputable def attempt
    (base : SPIDER.Correction.StoppedScheduledAttempt h oracle
      (canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X)
    (i : ℕ) :
    SPIDER.Correction.StoppedScheduledAttempt h oracle
      (canonicalStoppedRestartMeasure ν K hK) x₀ multiplier₀ params
      confidence K X :=
  StoppedAttempt.pullback base (noise (Ξ := Ξ) i)
    (measurePreserving_noise (Ξ := Ξ) (ν := ν) i)

/-- Each canonical restart attempt is the base attempt pulled back along its noise projection. -/
theorem attempt_eq_pullback
    (base : SPIDER.Correction.StoppedScheduledAttempt h oracle
      (canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X)
    (i : ℕ) :
    attempt (hK := hK) base i =
      StoppedAttempt.pullback base (noise (Ξ := Ξ) i)
        (measurePreserving_noise (Ξ := Ξ) (ν := ν) (K := K) (hK := hK) i) := by
  rfl

/-- The complete observable of a lifted canonical
attempt is the source observable evaluated on its coordinate noise. -/
@[simp] theorem finiteObservable_attempt
    (base : SPIDER.Correction.StoppedScheduledAttempt h oracle
      (canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X)
    (i : ℕ) (ω : CanonicalStoppedRestartSampleSpace Ξ) :
    stoppedAttemptFiniteObservable (attempt (hK := hK) base i) ω =
      stoppedAttemptFiniteObservable base (noise (Ξ := Ξ) i ω) := by
  unfold attempt
  exact StoppedAttempt.finiteObservable_pullback base
    (noise (Ξ := Ξ) i)
    (measurePreserving_noise (Ξ := Ξ) (ν := ν) i) ω

/-- One block observable records its selector and
the complete finite stopped-attempt observable generated by its noise. -/
@[expose] noncomputable def blockObservable
    (base : SPIDER.Correction.StoppedScheduledAttempt h oracle
      (canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X)
    (z : CanonicalStoppedRestartBlock Ξ) :
    ℕ × stoppedAttemptFiniteObservableType Ξ n m K :=
  (z.1, stoppedAttemptFiniteObservable base z.2)

/-- The joint selector-and-attempt observable of one
canonical block is measurable. -/
theorem measurable_blockObservable
    (base : SPIDER.Correction.StoppedScheduledAttempt h oracle
      (canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X) :
    Measurable (blockObservable base) := by
  exact measurable_fst.prodMk
    ((measurable_stoppedAttemptFiniteObservable base).comp measurable_snd)

/-- The common law of the joint selector-and-finite-attempt
observable is the pushforward of one canonical block law. -/
@[expose] noncomputable def jointObservableMeasure
    (base : SPIDER.Correction.StoppedScheduledAttempt h oracle
      (canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X) :
    Measure (ℕ × stoppedAttemptFiniteObservableType Ξ n m K) :=
  (canonicalStoppedRestartBlockMeasure ν K hK).map (blockObservable base)

/-- A single block observable has the canonical
joint observable law. -/
theorem blockObservable_hasLaw
    (base : SPIDER.Correction.StoppedScheduledAttempt h oracle
      (canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X) :
    ProbabilityTheory.HasLaw (blockObservable base)
      (jointObservableMeasure (hK := hK) base)
      (canonicalStoppedRestartBlockMeasure ν K hK) := by
  refine ⟨(measurable_blockObservable base).aemeasurable, ?_⟩
  rfl

/-- Within one canonical block, the uniform selector
is independent of the complete finite stopped-attempt observable. -/
theorem block_outputIndex_indep_finiteObservable
    (base : SPIDER.Correction.StoppedScheduledAttempt h oracle
      (canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X) :
    ProbabilityTheory.IndepFun
      (fun z : CanonicalStoppedRestartBlock Ξ ↦ z.1)
      (fun z ↦ stoppedAttemptFiniteObservable base z.2)
      (canonicalStoppedRestartBlockMeasure ν K hK) := by
  exact ProbabilityTheory.indepFun_prod measurable_id
    (measurable_stoppedAttemptFiniteObservable base)

/-- At every restart coordinate, the uniform selector is
independent of its complete finite stopped-attempt observable. -/
theorem outputIndex_indep_attempt
    (base : SPIDER.Correction.StoppedScheduledAttempt h oracle
      (canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X)
    (i : ℕ) :
    ProbabilityTheory.IndepFun (outputIndex (Ξ := Ξ) i)
      (fun ω ↦ stoppedAttemptFiniteObservable (attempt (hK := hK) base i) ω)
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

/-- The complete selector-and-finite-attempt observables are
mutually independent over all countably many restart coordinates. -/
theorem independent_attempt
    (base : SPIDER.Correction.StoppedScheduledAttempt h oracle
      (canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X) :
    ProbabilityTheory.iIndepFun
      (fun i ω ↦ (outputIndex (Ξ := Ξ) i ω,
        stoppedAttemptFiniteObservable (attempt (hK := hK) base i) ω))
      (canonicalStoppedRestartMeasure ν K hK) := by
  have hBlock : ProbabilityTheory.iIndepFun
      (fun i (ω : CanonicalStoppedRestartSampleSpace Ξ) ↦ ω i)
      (canonicalStoppedRestartMeasure ν K hK) := by
    exact ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ canonicalStoppedRestartBlockMeasure ν K hK)
      (X := fun _ z ↦ z) (fun _ ↦ measurable_id)
  have hComposed := hBlock.comp (fun _ ↦ blockObservable base)
    (fun _ ↦ measurable_blockObservable base)
  simpa only [Function.comp_def, blockObservable, outputIndex, noise,
    finiteObservable_attempt] using hComposed

/-- Every joint selector-and-attempt observable has one common
law, so the canonical independent attempt family is identically distributed. -/
theorem jointObservable_hasLaw
    (base : SPIDER.Correction.StoppedScheduledAttempt h oracle
      (canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X)
    (i : ℕ) :
    ProbabilityTheory.HasLaw
      (fun ω ↦ (outputIndex (Ξ := Ξ) i ω,
        stoppedAttemptFiniteObservable (attempt (hK := hK) base i) ω))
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
    (base : SPIDER.Correction.StoppedScheduledAttempt h oracle
      (canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X) :
    StoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := canonicalStoppedRestartMeasure ν K hK) (x₀ := x₀)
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
    (base : SPIDER.Correction.StoppedScheduledAttempt h oracle
      (canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X) :
    (ofStoppedAttempt (hK := hK) base).attempt = attempt (hK := hK) base := by
  rfl

/-- The restart assembled from a base attempt reads its selectors from the block coordinates. -/
@[simp] theorem ofStoppedAttempt_outputIndex
    (base : SPIDER.Correction.StoppedScheduledAttempt h oracle
      (canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X) :
    (ofStoppedAttempt (hK := hK) base).outputIndex = outputIndex (Ξ := Ξ) := by
  rfl

/-- A stopped scheduled attempt on the oracle product space gives a
safeguarded restart on the countable product of selector-and-noise blocks. -/
theorem safeguardedRestart_nonempty_of_stoppedAttempt
    (base : SPIDER.Correction.StoppedScheduledAttempt h oracle
      (canonicalProductMeasure ν) x₀ multiplier₀ params confidence K X) :
    Nonempty (StoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := canonicalStoppedRestartMeasure ν K hK) (x₀ := x₀)
      (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X)) :=
  ⟨ofStoppedAttempt (hK := hK) base⟩

end CanonicalStoppedRestart

/-- If the localization set is measurable, contains the initial point, and
satisfies the local region condition, the countable product space supports a
stopped safeguarded restart with independent uniform selectors. -/
theorem canonicalStoppedSafeguardedRestart_nonempty
    (confidence : ℝ) (K : ℕ) (hK : 2 ≤ K)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : StochasticRun.Localization.RegionCondition
      h oracle params confidence X) :
    Nonempty (StoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := canonicalStoppedRestartMeasure ν K hK) (x₀ := x₀)
      (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X)) := by
  exact CanonicalStoppedRestart.safeguardedRestart_nonempty_of_stoppedAttempt
    (hK := hK)
    (CanonicalStoppedAttempt.attempt (Q := SPIDER.refreshPeriod K)
      (B := SPIDER.refreshBatchSize K)
      (b := SPIDER.Correction.innerBatchSize h oracle params K)
      X hX initial_mem h_region K)

/-- Choose a stopped safeguarded restart on the countable selector-and-noise
product space under the local region hypotheses. Its selectors have the uniform
index law, each is independent of its finite attempt record, and the
selector-record pairs are mutually independent. -/
@[expose] noncomputable def canonicalStoppedSafeguardedRestart
    (confidence : ℝ) (K : ℕ) (hK : 2 ≤ K)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (h_region : StochasticRun.Localization.RegionCondition
      h oracle params confidence X) :
    StoppedSafeguardedRestart (h := h) (oracle := oracle)
      (ℙ := canonicalStoppedRestartMeasure ν K hK) (x₀ := x₀)
      (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X) :=
  Classical.choice (canonicalStoppedSafeguardedRestart_nonempty
    confidence K hK X hX initial_mem h_region)

end LALM.Correction

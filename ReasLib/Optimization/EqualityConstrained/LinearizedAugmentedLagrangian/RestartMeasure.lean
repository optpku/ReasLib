/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.InfinitePi
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CanonicalRun
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.UniformOutput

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

variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]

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

variable {K : ℕ} {hK : 2 ≤ K}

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

end CanonicalStoppedRestart

end LALM.Correction

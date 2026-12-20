/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.Translation
public import ReasLib.Probability.Kernel.Matrix
public import ReasLib.Probability.TransitionMatrix
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# Transition matrices of translation kernels

For a step law on the integers, the singleton masses of the translated laws
form a stochastic matrix whose entries depend only on the displacement.
Reconstructing a kernel from this matrix recovers the translation kernel,
with the step law in its origin row. The converse holds for a translation-invariant
matrix on a countable discrete additive commutative group with a probability origin row.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open MeasureTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory.Kernel

/-- The step matrix of an integer translation kernel records, in entry `(x, y)`,
the mass of the singleton `{y}` in the row at `x`. -/
@[expose] noncomputable def translateStepMatrix (ν : ProbabilityMeasure ℤ) : ℤ → ℤ → ℝ≥0∞ :=
  fun x y ↦ translate (ν : Measure ℤ) x {y}

/-- Reconstructing a kernel from the singleton-mass step matrix recovers the integer
translation kernel of the step law. -/
theorem discreteMatrixKernel_translateStepMatrix (ν : ProbabilityMeasure ℤ) :
    discreteMatrixKernel (translateStepMatrix ν) = translate (ν : Measure ℤ) := by
  ext x s hs
  have hrow : discreteMatrixKernel (translateStepMatrix ν) x = translate (ν : Measure ℤ) x :=
    Measure.ext_of_singleton fun y ↦ discreteMatrixKernel_singleton (translateStepMatrix ν) x y
  exact congrArg (fun μ : Measure ℤ ↦ μ s) hrow

/-- The singleton masses in each step-matrix row sum to one. -/
theorem isStochasticMatrix_translateStepMatrix (ν : ProbabilityMeasure ℤ) :
    IsStochasticMatrix (translateStepMatrix ν) := by
  intro x
  rw [← discreteMatrixKernel_univ, discreteMatrixKernel_translateStepMatrix]
  exact measure_univ

/-- Each entry of the integer translation step matrix equals the origin-row entry at
the displacement `y - x`. -/
theorem isTranslationInvariant_translateStepMatrix (ν : ProbabilityMeasure ℤ) :
    IsTranslationInvariantStepMatrix (translateStepMatrix ν) := by
  intro x y
  unfold translateStepMatrix
  rw [translate_apply_singleton, translate_apply_singleton, sub_zero]

/-- The origin row of the reconstructed integer translation kernel is the step law itself. -/
theorem discreteMatrixKernel_translateStepMatrix_zero (ν : ProbabilityMeasure ℤ) :
    discreteMatrixKernel (translateStepMatrix ν) 0 = (ν : Measure ℤ) := by
  rw [discreteMatrixKernel_translateStepMatrix, translate_apply, Measure.dirac_zero_conv]

/-- A translation-invariant matrix on a countable discrete measurable additive commutative
group gives the translation kernel of any probability measure equal to its origin row. -/
theorem discreteMatrixKernel_eq_translate {G : Type*} [AddCommGroup G] [Countable G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G]
    (p : G → G → ℝ≥0∞) (ν : ProbabilityMeasure G)
    (hrow : (ν : Measure G) = discreteMatrixKernel p 0)
    (htranslation : IsTranslationInvariantStepMatrix p) :
    discreteMatrixKernel p = translate (ν : Measure G) := by
  apply Kernel.ext
  intro x
  apply Measure.ext_of_singleton
  intro y
  rw [discreteMatrixKernel_apply_singleton, htranslation x y, translate_apply_singleton, hrow,
    discreteMatrixKernel_apply_singleton]

end ProbabilityTheory.Kernel

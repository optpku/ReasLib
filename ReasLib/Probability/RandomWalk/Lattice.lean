/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import ReasLib.Data.Int.LatticePoint
public import ReasLib.Probability.Kernel.Matrix
public import ReasLib.Probability.Kernel.Translation
public import ReasLib.Probability.TransitionMatrix
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.Distributions.Uniform
public import ReasLib.Probability.PMF.Uniform

/-!
# Translation-invariant random walks on the integer lattice

A lattice increment law defines a stochastic step matrix by translating the law to
each starting site. Conversely, the row at the origin determines every row of a
translation-invariant Markov kernel. The symmetric simple walk chooses a coordinate
and a sign uniformly.

Subtracting two independent increments of a common law gives the convolution of
that law with its reflection. The `n`-step law of the resulting difference walk
from the origin is the convolution of the base `n`-step law with its reflection.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 17 and 18.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- The step matrix for a lattice increment law `ν` gives the singleton masses of its
translation kernel. -/
@[expose] noncomputable def latticeConvolutionStepMatrix {d : ℕ} (ν : PMF (LatticePoint d)) :
    LatticePoint d → LatticePoint d → ℝ≥0∞ :=
  fun x y ↦ Kernel.translate ν.toMeasure x {y}

/-- The discrete kernel of the lattice step matrix for `ν` is the translation kernel
of the increment measure. -/
theorem latticeConvolutionStepMatrixKernel_eq {d : ℕ} (ν : PMF (LatticePoint d)) :
    discreteMatrixKernel (latticeConvolutionStepMatrix ν) = Kernel.translate ν.toMeasure := by
  -- On the countable lattice, the singleton masses determine each row measure.
  apply Kernel.ext
  intro x
  apply Measure.ext_of_singleton
  intro y
  exact discreteMatrixKernel_singleton (latticeConvolutionStepMatrix ν) x y

/-- The lattice step matrix for `ν` is translation invariant: each entry depends only on
the displacement between its endpoints. -/
theorem latticeConvolutionStepMatrix_isTranslationInvariant {d : ℕ} (ν : PMF (LatticePoint d)) :
    IsTranslationInvariantStepMatrix (latticeConvolutionStepMatrix ν) := by
  intro x y
  -- Both singleton masses come from the same increment `y - x`.
  change Kernel.translate ν.toMeasure x {y} = Kernel.translate ν.toMeasure 0 {y - x}
  rw [Kernel.translate_apply_singleton, Kernel.translate_apply_singleton, sub_zero]

/-- The origin row of the lattice step matrix kernel recovers the increment measure. -/
theorem latticeConvolutionStepMatrix_originRow_eq {d : ℕ} (ν : PMF (LatticePoint d)) :
    discreteMatrixKernel (latticeConvolutionStepMatrix ν) 0 = ν.toMeasure := by
  -- Translation by zero leaves the increment measure unchanged.
  rw [latticeConvolutionStepMatrixKernel_eq, Kernel.translate_apply, Measure.dirac_zero_conv]

/-- The one-step law of symmetric simple random walk on `ℤ^d`: choose a coordinate uniformly and
then choose one of the two signs with equal probability. -/
@[expose] noncomputable def symmetricSimpleRandomWalkStepPMF (d : ℕ) [NeZero d] :
    PMF (LatticePoint d) :=
  (PMF.uniformOnFintype (Bool × Fin d)).map
    (fun s ↦ if s.1 then Pi.single s.2 (1 : ℤ) else Pi.single s.2 (-1))

/-- Every lattice increment law `ν` induces a translation-invariant step matrix whose
discrete kernel is the corresponding translation kernel and whose origin row recovers `ν`. -/
theorem latticeConvolutionStepMatrix_spec {d : ℕ} (ν : PMF (LatticePoint d)) :
    discreteMatrixKernel (latticeConvolutionStepMatrix ν) = Kernel.translate ν.toMeasure ∧
      IsTranslationInvariantStepMatrix (latticeConvolutionStepMatrix ν) ∧
      discreteMatrixKernel (latticeConvolutionStepMatrix ν) 0 = ν.toMeasure :=
  ⟨latticeConvolutionStepMatrixKernel_eq ν, latticeConvolutionStepMatrix_isTranslationInvariant ν,
    latticeConvolutionStepMatrix_originRow_eq ν⟩

end ProbabilityTheory

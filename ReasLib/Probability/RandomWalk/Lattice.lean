/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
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

import Mathlib.Tactic.FunProp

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
open scoped ENNReal MeasureTheory ProbabilityTheory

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

/-- The origin row of a translation-invariant lattice step matrix
reconstructs every singleton transition probability after translation. -/
lemma translationInvariantOriginRow_step_eq
    {d : ℕ} (p : LatticePoint d → LatticePoint d → ENNReal)
    (htranslation : IsTranslationInvariantStepMatrix p)
    [hMarkov : IsMarkovKernel (discreteMatrixKernel p)]
    (x y : LatticePoint d) :
    Kernel.translate ((discreteMatrixKernel p 0).toPMF.toMeasure) x {y} =
      p x y := by
  rw [Kernel.translate_apply_singleton, Measure.toPMF_toMeasure, discreteMatrixKernel_singleton]
  exact (htranslation x y).symm

/-- A translation-invariant discrete lattice kernel is the
convolution kernel driven by its row at the origin. -/
lemma translationInvariantDiscreteKernel_eq_translate
    {d : ℕ} (p : LatticePoint d → LatticePoint d → ENNReal)
    (htranslation : IsTranslationInvariantStepMatrix p)
    [hMarkov : IsMarkovKernel (discreteMatrixKernel p)] :
    Kernel.translate ((discreteMatrixKernel p 0).toPMF.toMeasure) =
      discreteMatrixKernel p := by
  apply Kernel.ext
  intro x
  apply Measure.ext_of_singleton
  intro y
  rw [translationInvariantOriginRow_step_eq p htranslation, discreteMatrixKernel_singleton]

/-- The free difference increment law is the distribution of `U - V`
for two independent lattice increments with common law `ν`. -/
@[expose] noncomputable def differenceStepPMF {d : ℕ} (ν : PMF (LatticePoint d)) :
    PMF (LatticePoint d) :=
  let μ : Measure (LatticePoint d × LatticePoint d) := ν.toMeasure.prod ν.toMeasure
  let subtract : LatticePoint d × LatticePoint d → LatticePoint d := fun s ↦ s.1 - s.2
  Measure.toPMF (μ.map subtract)
    (h := by dsimp [μ]; infer_instance)

/-- The singleton-mass step matrix of the lattice walk with independent difference increments. -/
@[expose] noncomputable def differenceStepMatrix {d : ℕ} (ν : PMF (LatticePoint d)) :
    LatticePoint d → LatticePoint d → ENNReal :=
  latticeConvolutionStepMatrix (differenceStepPMF ν)

/-- The singleton masses of the translation kernel of a lattice increment law sum to one
in each row. -/
theorem latticeConvolutionStepMatrix_isStochastic {d : ℕ} (ν : PMF (LatticePoint d)) :
    IsStochasticMatrix (latticeConvolutionStepMatrix ν) := by
  intro x
  rw [← discreteMatrixKernel_univ, latticeConvolutionStepMatrixKernel_eq]
  exact measure_univ

/-- The difference step law is the convolution of `ν` with the
reflected law `x ↦ -x`. -/
lemma differenceStepPMF_toMeasure_eq_conv_map_neg
    {d : ℕ} (ν : PMF (LatticePoint d)) :
    (differenceStepPMF ν).toMeasure =
      ν.toMeasure ∗ (ν.toMeasure.map (fun x : LatticePoint d ↦ -x)) := by
  -- Proof comment: rewrite `(u, v) ↦ u - v` as addition after negating the second coordinate,
  -- then identify the pushed-forward product measure with the corresponding convolution.
  rw [differenceStepPMF, Measure.toPMF_toMeasure]
  calc
    (ν.toMeasure.prod ν.toMeasure).map (fun s : LatticePoint d × LatticePoint d ↦ s.1 - s.2) =
        ((ν.toMeasure.prod ν.toMeasure).map
          (Prod.map id (fun x : LatticePoint d ↦ -x))).map
          (fun s : LatticePoint d × LatticePoint d ↦ s.1 + s.2) := by
            rw [Measure.map_map (by fun_prop) (by fun_prop)]
            rfl
    _ =
        (ν.toMeasure.prod (ν.toMeasure.map (fun x : LatticePoint d ↦ -x))).map
          (fun s : LatticePoint d × LatticePoint d ↦ s.1 + s.2) := by
            congr 1
            simpa [Measure.map_id] using
              (Measure.map_prod_map
                (μa := ν.toMeasure) (μc := ν.toMeasure)
                (f := id) (g := fun x : LatticePoint d ↦ -x)
                (by fun_prop) (by fun_prop)).symm
    _ = ν.toMeasure ∗ (ν.toMeasure.map (fun x : LatticePoint d ↦ -x)) := by
          rfl

/-- The `n`-step origin law of the free difference walk is the
convolution of the base `n`-step origin law with its reflected image. -/
lemma differenceKernelPow_origin_eq_conv_originLaw
    {d : ℕ} (ν : PMF (LatticePoint d)) :
    ∀ n : ℕ,
      ((Kernel.translate (differenceStepPMF ν).toMeasure ^ n) (0 : LatticePoint d)) =
        ((Kernel.translate ν.toMeasure ^ n) (0 : LatticePoint d)) ∗
          (((Kernel.translate ν.toMeasure ^ n) (0 : LatticePoint d)).map
            (fun x : LatticePoint d ↦ -x)) := by
  intro n
  induction n with
  | zero =>
      -- Proof comment: at time `0`, both the free difference walk and the base walk start from
      -- the origin Dirac mass.
      change Measure.dirac (0 : LatticePoint d) =
        Measure.dirac (0 : LatticePoint d) ∗
          (Measure.dirac (0 : LatticePoint d)).map (fun x : LatticePoint d ↦ -x)
      simp
  | succ n ih =>
      let μn : Measure (LatticePoint d) :=
        ((Kernel.translate ν.toMeasure ^ n) (0 : LatticePoint d))
      let negHom : LatticePoint d →+ LatticePoint d :=
        { toFun := fun x ↦ -x
          map_zero' := by simp
          map_add' := by
            intro x y
            simpa using neg_add x y }
      have hmap :
          (μn ∗ ν.toMeasure).map (fun x : LatticePoint d ↦ -x) =
            (μn.map (fun x : LatticePoint d ↦ -x)) ∗
              (ν.toMeasure.map (fun x : LatticePoint d ↦ -x)) := by
        -- Proof comment: reflection is an additive homomorphism, so it distributes over
        -- convolution.
        simpa [μn, negHom] using
          (Measure.map_conv_addMonoidHom
            (μ := μn) (ν := ν.toMeasure) negHom (by fun_prop))
      have hbaseSucc :
          ((Kernel.translate ν.toMeasure ^ (n + 1)) (0 : LatticePoint d)) =
            μn ∗ ν.toMeasure := by
        -- Proof comment: one extra base step convolves the `n`-step origin law with `ν`.
        simpa [μn] using
          (Kernel.translate_pow_succ_apply_zero (μ := ν.toMeasure) n)
      -- Proof comment: evolve both independent coordinates by one more `ν`-step and regroup the
      -- resulting convolution factors into the reflected `(n + 1)`-step origin law.
      calc
        ((Kernel.translate (differenceStepPMF ν).toMeasure ^ (n + 1))
            (0 : LatticePoint d)) =
            (μn ∗ (μn.map (fun x : LatticePoint d ↦ -x))) ∗
              (ν.toMeasure ∗ (ν.toMeasure.map (fun x : LatticePoint d ↦ -x))) := by
              rw [Kernel.translate_pow_succ_apply_zero, ih,
                differenceStepPMF_toMeasure_eq_conv_map_neg]
        _ = μn ∗ ((μn.map (fun x : LatticePoint d ↦ -x)) ∗
              (ν.toMeasure ∗ (ν.toMeasure.map (fun x : LatticePoint d ↦ -x)))) := by
              rw [Measure.conv_assoc]
        _ = μn ∗ (((μn.map (fun x : LatticePoint d ↦ -x)) ∗ ν.toMeasure) ∗
              (ν.toMeasure.map (fun x : LatticePoint d ↦ -x))) := by
              congr 1
              rw [← Measure.conv_assoc]
        _ = μn ∗ (((ν.toMeasure ∗ (μn.map (fun x : LatticePoint d ↦ -x)))) ∗
              (ν.toMeasure.map (fun x : LatticePoint d ↦ -x))) := by
              congr 1
              rw [Measure.conv_comm (μn.map (fun x : LatticePoint d ↦ -x)) ν.toMeasure]
        _ = ((μn ∗ ν.toMeasure) ∗
              (μn.map (fun x : LatticePoint d ↦ -x))) ∗
              (ν.toMeasure.map (fun x : LatticePoint d ↦ -x)) := by
              rw [← Measure.conv_assoc, ← Measure.conv_assoc]
        _ = (μn ∗ ν.toMeasure) ∗
              ((μn.map (fun x : LatticePoint d ↦ -x)) ∗
                (ν.toMeasure.map (fun x : LatticePoint d ↦ -x))) := by
              rw [Measure.conv_assoc]
        _ = (μn ∗ ν.toMeasure) ∗ ((μn ∗ ν.toMeasure).map (fun x : LatticePoint d ↦ -x)) := by
              rw [← hmap]
        _ = ((Kernel.translate ν.toMeasure ^ (n + 1)) (0 : LatticePoint d)) ∗
              (((Kernel.translate ν.toMeasure ^ (n + 1)) (0 : LatticePoint d)).map
                (fun x : LatticePoint d ↦ -x)) := by
              rw [hbaseSucc]

end ProbabilityTheory

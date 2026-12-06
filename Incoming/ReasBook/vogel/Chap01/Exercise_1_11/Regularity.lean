/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.Fredholm.Regularity

/-!
# Gaussian blur regularity

The Gaussian kernel and the pointwise blur are smooth on the real line, and the blur
of a real `L²(0, 1)` datum admits a globally smooth representative.
-/

open scoped ContDiff

/-- A real `L²` class admits a representative that is infinitely differentiable on `s`. -/
public abbrev Fredholm1D.HasContDiffRepresentativeOn
    (μ : MeasureTheory.Measure ℝ) (s : Set ℝ) (f : MeasureTheory.Lp ℝ 2 μ) : Prop :=
  MeasureTheory.Lp.HasContDiffRepresentativeOn μ s f

#check (_root_.MeasureTheory.Lp.HasContDiffRepresentativeOn :
  (μ : MeasureTheory.Measure ℝ) → Set ℝ → MeasureTheory.Lp ℝ 2 μ → Prop)

#check (_root_.MeasureTheory.Lp.hasContDiffRepresentativeOn_iff :
  ∀ (μ : MeasureTheory.Measure ℝ) (s : Set ℝ) (f : MeasureTheory.Lp ℝ 2 μ),
    MeasureTheory.Lp.HasContDiffRepresentativeOn μ s f ↔
      ∃ g : ℝ → ℝ, ∃ h_mem : MeasureTheory.MemLp g 2 μ,
        h_mem.toLp g = f ∧ ContDiffOn ℝ ∞ g s)

#check (_root_.Fredholm1D.gaussianKernel_contDiff :
  ∀ C γ : ℝ, ContDiff ℝ ∞ (Fredholm1D.gaussianKernel C γ))

#check (_root_.Fredholm1D.gaussianBlurFunction_contDiff :
  ∀ (C γ : ℝ) (z : MeasureTheory.Lp ℝ 2 Fredholm1D.unitIntervalMeasure),
    ContDiff ℝ ∞ (Fredholm1D.gaussianBlurFunction C γ z))

/- vogel | Chap01.Exercise_1_11 | ComputationalMethodsInverseProblems_Vogel_2002.Chap01.Exercise_1_11.Regularity -/
#check (_root_.Fredholm1D.gaussianBlurL2_hasSmoothRepresentative :
  ∀ (C γ : ℝ) (z : MeasureTheory.Lp ℝ 2 Fredholm1D.unitIntervalMeasure),
    MeasureTheory.Lp.HasContDiffRepresentativeOn Fredholm1D.unitIntervalMeasure Set.univ
      (Fredholm1D.gaussianBlurL2 C γ z))

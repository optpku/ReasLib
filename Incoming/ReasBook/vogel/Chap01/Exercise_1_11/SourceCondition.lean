/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.Fredholm.Regularity

/-!
# The Gaussian Fredholm source condition

The adjoint source condition for the Gaussian Fredholm blur gives a globally smooth
representative of the true solution.
-/

/- vogel | Chap01.Exercise_1_11 | ComputationalMethodsInverseProblems_Vogel_2002.Chap01.Exercise_1_11.SourceCondition
Vogel, Exercise 1.11. For the continuous Fredholm operator `(1.1)` with the Gaussian kernel,
the source condition `fTrue = K^* z` with `z ∈ L²(0, 1)` forces the true solution to be
smooth: `fTrue` admits a globally `C^∞` representative.

The Gaussian `L²(0, 1)` blur is self-adjoint (`gaussianBlurL2_adjoint_eq`), so the source
condition is the same as asking `fTrue` to be in the range of the smoothing operator
`gaussianBlurL2`, whose values are smooth (`gaussianBlurL2_hasSmoothRepresentative`). -/
#check (_root_.Fredholm1D.sourceCondition_hasSmoothRepresentative :
  ∀ (C γ : ℝ) (fTrue z : MeasureTheory.Lp ℝ 2 Fredholm1D.unitIntervalMeasure),
    fTrue = ContinuousLinearMap.adjoint (Fredholm1D.gaussianBlurL2 C γ) z →
      MeasureTheory.Lp.HasContDiffRepresentativeOn Fredholm1D.unitIntervalMeasure Set.univ fTrue)

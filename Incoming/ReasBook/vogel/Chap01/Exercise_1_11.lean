/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.Fredholm.Regularity

/-!
# Vogel's Exercise 1.11

Vogel, *Computational Methods for Inverse Problems*: for the continuous Gaussian Fredholm
operator `(1.1)`, the source condition `f_true = K^* z` with `z ∈ L²(0, 1)` implies that
`f_true` admits a globally smooth representative.

The original source groups the results as follows.

* `Operator.lean` bundles `(1.1)` with the Gaussian kernel as the continuous linear operator
  `Fredholm1D.gaussianBlurL2` on `L²(0, 1)`, shows it realizes the pointwise source operator
  `(1.1)` (`gaussianBlurL2_realizesOperator`) and that it is self-adjoint
  (`gaussianBlurL2_adjoint_eq`).
* `Regularity.lean` shows that the blur is infinitely differentiable, i.e. that the values of
  `K` are smooth (`gaussianBlurL2_hasSmoothRepresentative`).
* `SourceCondition.lean` derives the exercise's conclusion: the source condition forces the
  true solution to be smooth (`sourceCondition_hasSmoothRepresentative`).
-/

#check (_root_.Fredholm1D.gaussianBlurL2_realizesOperator :
  ∀ (C γ : ℝ) (f : MeasureTheory.Lp ℝ 2 Fredholm1D.unitIntervalMeasure),
    Fredholm1D.gaussianBlurFunction C γ f =
      Fredholm1D.operator (Fredholm1D.gaussianKernel C γ) f)

#check (_root_.Fredholm1D.gaussianBlurL2_adjoint_eq :
  ∀ C γ : ℝ,
    ContinuousLinearMap.adjoint (Fredholm1D.gaussianBlurL2 C γ) = Fredholm1D.gaussianBlurL2 C γ)

#check (_root_.Fredholm1D.gaussianBlurL2_hasSmoothRepresentative :
  ∀ (C γ : ℝ) (z : MeasureTheory.Lp ℝ 2 Fredholm1D.unitIntervalMeasure),
    MeasureTheory.Lp.HasContDiffRepresentativeOn Fredholm1D.unitIntervalMeasure Set.univ
      (Fredholm1D.gaussianBlurL2 C γ z))

/- vogel | Chap01.Exercise_1_11 | ComputationalMethodsInverseProblems_Vogel_2002.Chap01.Exercise_1_11
The adjoint source condition for the Gaussian Fredholm operator in formula (1.1) gives a
globally smooth representative of the true solution.
-/
#check (_root_.Fredholm1D.sourceCondition_hasSmoothRepresentative :
  ∀ (C γ : ℝ) (fTrue z : MeasureTheory.Lp ℝ 2 Fredholm1D.unitIntervalMeasure),
    fTrue = ContinuousLinearMap.adjoint (Fredholm1D.gaussianBlurL2 C γ) z →
      MeasureTheory.Lp.HasContDiffRepresentativeOn Fredholm1D.unitIntervalMeasure Set.univ fTrue)

/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.Fredholm.L2
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import ReasLib.MeasureTheory.Function.L2

/-!
# The Gaussian blur operator in Vogel's Exercise 1.11

The operator acts on real `L²(0, 1)` for Lebesgue measure restricted to the open
unit interval. Its pointwise representative is the Gaussian specialization of
the Fredholm operator in formula (1.1), and its symmetric kernel makes the
continuous linear operator self-adjoint.
-/

open Fredholm1D MeasureTheory
open scoped RealInnerProductSpace

#check (_root_.Fredholm1D.unitIntervalMeasure : Measure ℝ)

#check (_root_.Fredholm1D.gaussianBlurFunction :
  ∀ C γ : ℝ, Lp ℝ 2 unitIntervalMeasure → ℝ → ℝ)

#check (_root_.Fredholm1D.gaussianBlurFunction_apply :
  ∀ (C γ : ℝ) (f : Lp ℝ 2 unitIntervalMeasure) (x : ℝ),
    gaussianBlurFunction C γ f x =
      ∫ t, gaussianKernel C γ (x - t) * f t ∂unitIntervalMeasure)

#check (_root_.Fredholm1D.norm_gaussianKernel_le :
  ∀ C γ t : ℝ, ‖gaussianKernel C γ t‖ ≤ |C|)

#check (_root_.Fredholm1D.integrable_gaussianSection :
  ∀ (C γ x : ℝ) (f : Lp ℝ 2 unitIntervalMeasure),
    Integrable (fun t ↦ gaussianKernel C γ (x - t) * f t) unitIntervalMeasure)

#check (_root_.Fredholm1D.isProbabilityMeasure_unitIntervalMeasure :
  IsProbabilityMeasure unitIntervalMeasure)

#check (_root_.Fredholm1D.integral_norm_unitInterval_le :
  ∀ f : Lp ℝ 2 unitIntervalMeasure, (∫ t, ‖f t‖ ∂unitIntervalMeasure) ≤ ‖f‖)

#check (_root_.Fredholm1D.norm_gaussianBlurFunction_le :
  ∀ (C γ : ℝ) (f : Lp ℝ 2 unitIntervalMeasure) (x : ℝ),
    ‖gaussianBlurFunction C γ f x‖ ≤ |C| * (∫ t, ‖f t‖ ∂unitIntervalMeasure))

#check (_root_.Fredholm1D.gaussianBlurFunction_memLp :
  ∀ (C γ : ℝ) (f : Lp ℝ 2 unitIntervalMeasure),
    MemLp (gaussianBlurFunction C γ f) 2 unitIntervalMeasure)

#check (_root_.Fredholm1D.gaussianBlurL2_map_add :
  ∀ (C γ : ℝ) (f g : Lp ℝ 2 unitIntervalMeasure),
    (gaussianBlurFunction_memLp C γ (f + g)).toLp (gaussianBlurFunction C γ (f + g)) =
      (gaussianBlurFunction_memLp C γ f).toLp (gaussianBlurFunction C γ f) +
        (gaussianBlurFunction_memLp C γ g).toLp (gaussianBlurFunction C γ g))

#check (_root_.Fredholm1D.gaussianBlurL2_map_smul :
  ∀ (C γ a : ℝ) (f : Lp ℝ 2 unitIntervalMeasure),
    (gaussianBlurFunction_memLp C γ (a • f)).toLp (gaussianBlurFunction C γ (a • f)) =
      a • (gaussianBlurFunction_memLp C γ f).toLp (gaussianBlurFunction C γ f))

#check (_root_.Fredholm1D.gaussianBlurL2_continuous :
  ∀ C γ : ℝ, Continuous (fun f : Lp ℝ 2 unitIntervalMeasure ↦
    (gaussianBlurFunction_memLp C γ f).toLp (gaussianBlurFunction C γ f)))

#check (_root_.Fredholm1D.gaussianBlurL2 :
  ∀ C γ : ℝ, Lp ℝ 2 unitIntervalMeasure →L[ℝ] Lp ℝ 2 unitIntervalMeasure)

#check (_root_.Fredholm1D.gaussianBlurL2_apply :
  ∀ (C γ : ℝ) (f : Lp ℝ 2 unitIntervalMeasure),
    gaussianBlurL2 C γ f = (gaussianBlurFunction_memLp C γ f).toLp (gaussianBlurFunction C γ f))

/- Pointwise realization of formula (1.1) for the Gaussian difference kernel. -/
#check (_root_.Fredholm1D.gaussianBlurL2_realizesOperator :
  ∀ (C γ : ℝ) (f : Lp ℝ 2 unitIntervalMeasure),
    gaussianBlurFunction C γ f = operator (gaussianKernel C γ) f)

#check (_root_.Fredholm1D.gaussianKernel_neg :
  ∀ C γ s : ℝ, gaussianKernel C γ (-s) = gaussianKernel C γ s)

#check (_root_.MeasureTheory.L2.inner_eq_integral_mul :
  ∀ f g : Lp ℝ 2 unitIntervalMeasure,
    inner ℝ f g = ∫ x, f x * g x ∂unitIntervalMeasure)

#check (_root_.Fredholm1D.inner_gaussianBlurL2_swap :
  ∀ (C γ : ℝ) (f g : Lp ℝ 2 unitIntervalMeasure),
    inner ℝ (gaussianBlurL2 C γ f) g = inner ℝ f (gaussianBlurL2 C γ g))

/- vogel | Chap01.Exercise_1_11 | ComputationalMethodsInverseProblems_Vogel_2002.Chap01.Exercise_1_11.Operator
The Gaussian Fredholm blur is self-adjoint on real `L²(0, 1)` for every amplitude and width.
-/
#check (_root_.Fredholm1D.gaussianBlurL2_adjoint_eq :
  ∀ C γ : ℝ, ContinuousLinearMap.adjoint (gaussianBlurL2 C γ) = gaussianBlurL2 C γ)
